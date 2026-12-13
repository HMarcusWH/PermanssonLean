"""Explicit real-kernel controls for the enclosing dynamic-runtime candidate.

This program never supplies backend admission. It executes only a separately
pinned, prebuilt copy of the receiver's fixed C fixture. All worker launches go
through RuntimeSupervisorCandidate inside the same run_contained boundary used
by registered pipelines. Missing privileges, cgroup delegation, runtime assets
or explicit --run produce BLOCKED/NOT_EXECUTED, never a simulated kernel pass.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import signal
import stat
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.errors import AppError
from permansson_app.strict_json import strict_loads
from permansson_app.federation.aggregate_budget_v2 import AggregateLimits
from permansson_app.federation.runtime_closure_v2 import RuntimeClosure, executable_elf, inspect_runtime
from permansson_app.federation.runtime_supervisor_candidate_v2 import RuntimeSupervisorCandidate
from permansson_app.federation.static_supervisor_candidate_v2 import AUTHORITY, ROLES
from permansson_app.federation.whole_run_candidate_v2 import run_contained
from permansson_app.federation.worker_supervisor_v2 import CgroupBudgetDomain
from verification.research.static_supervisor_kernel_qualification_v2 import preflight as static_preflight

C_SOURCE = ROOT / "verification/research/fixtures/static_supervisor_probe_v2.c"
FIXTURE_SOURCE = "receiver/static_supervisor_probe_v2.c"
OK = sha256(b"OK\n").hexdigest()
PASS = "OBSERVED_PASS_RUNTIME_PIPELINE_SCOPE_ONLY"
FORMAT = "Permansson.RuntimePipelineKernelObservation.v2"
MAX_REPORT = 256 * 1024
CPU_LIMIT = 400_000
LIFETIME_WALL_NS = 8_000_000_000

# These identifiers are stable standalone-harness controls, not default-suite
# test IDs. Every row must execute against a real kernel to obtain PASS.
CONTROLS = {
    "I05.D01": ("two individually bounded workers exhaust the enclosing CPU budget", "joint_cpu"),
    "I05.D02": ("cancellation kills workers and detached descendants", "cancel"),
    "I05.D03": ("forbidden fork expansion hits the real pids ceiling", "pids"),
    "I05.D04": ("fresh nested worker domains cannot reset the enclosing budget", "nested_reset"),
    "I05.D05": ("stdout stderr and artifact jointly exhaust one output budget", "output"),
    "I05.RUNTIME.MEMORY": ("concurrent worker memory exceeds one kernel ceiling", "memory"),
    "I05.RUNTIME.RETRY": ("failed attempt CPU remains charged to its retry", "retry"),
    "I05.RUNTIME.ORPHAN": ("leader exit cannot leave a detached descendant", "orphan"),
    "I05.RUNTIME.MIGRATION": ("worker cannot migrate out of its kernel domain", "migration"),
    "I05.RUNTIME.COUNTER_RESET": ("worker cannot reset counters or limits", "counter_reset"),
    "I05.RUNTIME.NO_NETWORK": ("dynamic runtime cannot fetch sources or execute input", "network"),
    "I05.RUNTIME.SUPERVISOR_DEATH": ("host death closes the enclosing lifetime guard", "death"),
    "I05.RUNTIME.SUPERVISOR_STOP": ("stopped host cannot suspend the enclosing wall ceiling", "stop"),
    "I05.RUNTIME.GUARD_DEATH": ("enclosing guard loss rejects output and kills descendants", "guard_death"),
    "I05.RUNTIME.TRUSTED_CPU": ("trusted receiver computation consumes the enclosing CPU budget", "trusted_cpu"),
    "I05.RUNTIME.PUBLICATION": ("publication follows stage success and full quiescence", "publication"),
    "I05.RUNTIME.FAILED_PUBLICATION": ("failed provider output cannot be published", "failed_publication"),
    "I05.RUNTIME.DECODE_PUBLICATION": ("final receiver decode failure cannot publish", "decode_publication"),
}
LIFECYCLE = {"cancel", "death", "stop", "guard_death"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def wire(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")


def read_json(path):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and info.st_size <= MAX_REPORT,
            "bounded regular harness evidence required")
    return strict_loads(path.read_bytes(), max_bytes=MAX_REPORT)


def write_once(path, value):
    raw = wire(value)
    require(len(raw) <= MAX_REPORT, "harness evidence exceeds fixed bound")
    fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_CLOEXEC | os.O_NOFOLLOW, 0o600)
    try:
        offset = 0
        while offset < len(raw):
            offset += os.write(fd, raw[offset:])
        os.fsync(fd)
    finally:
        os.close(fd)


def selected_runtime(args):
    require(args.runtime_root is not None and args.runtime_manifest_sha256 is not None,
            "independently pinned, preprovisioned dynamic fixture closure is required")
    closure = RuntimeClosure(args.runtime_root.absolute(), args.runtime_manifest_sha256)
    value = inspect_runtime(closure)
    require(set(value["programs"]) == {"probe"}, "fixture closure must have exactly the fixed probe role")
    require(len(value["files"]) <= 32 and value["bytes"] <= 16 * 1024**2,
            "qualification fixture runtime exceeds its preparation bound")
    require(FIXTURE_SOURCE in value["files"] and
            (closure.root / FIXTURE_SOURCE).read_bytes() == C_SOURCE.read_bytes(),
            "runtime must retain the exact receiver fixture source")
    probe = closure.root / value["programs"]["probe"]
    elf = executable_elf(probe.read_bytes())
    require(elf["interpreter"] is not None, "a static fixture does not test the dynamic runtime boundary")
    return closure, {"manifest_sha256": closure.manifest_sha256,
        "closure_sha256": value["closure_sha256"], "probe_sha256": value["files"][value["programs"]["probe"]]["sha256"],
        "fixture_source_sha256": sha256(C_SOURCE.read_bytes()).hexdigest(), "interpreter": elf["interpreter"],
        "toolchain_declaration": value["toolchain"], "build_provenance": "INDEPENDENT_REVIEW_REQUIRED"}


def preflight(args):
    host = static_preflight(args.delegation, args.runtime_parent)
    reasons = list(host["reasons"])
    if type(args.worker_uid) is not int or args.worker_uid < 65536:
        reasons.append("DEDICATED_HIGH_WORKER_UID_REQUIRED")
    if sys.platform == "linux" and len(os.listdir("/proc/self/task")) != 1:
        reasons.append("SINGLE_THREADED_RECEIVER_REQUIRED")
    if not hasattr(os, "pidfd_open") or not hasattr(signal, "pidfd_send_signal"):
        reasons.append("IDENTITY_BOUND_GUARD_SIGNAL_UNAVAILABLE")
    runtime = None
    try:
        _, runtime = selected_runtime(args)
    except (OSError, AppError, ValueError, TypeError) as exc:
        reasons.append("DYNAMIC_FIXTURE_PROVISION_REJECTED:" + str(exc)[:500])
    return {"eligible_for_explicit_runtime_probe": not reasons, "reasons": reasons,
            "platform": host["platform"], "runtime": runtime}


def outer_limits(**updates):
    values = {"cpu_us": 10_000_000, "wall_ns": 30_000_000_000,
              "memory_bytes": 1024**3, "pids": 32, "output_bytes": MAX_REPORT}
    values.update(updates)
    return AggregateLimits(**values)


def inner_limits(**updates):
    values = {"cpu_us": 5_000_000, "wall_ns": 20_000_000_000,
              "memory_bytes": 96 * 1024**2, "pids": 8, "output_bytes": 64 * 1024}
    values.update(updates)
    return AggregateLimits(**values)


def new_supervisor(args, delegation, limits):
    closure = RuntimeClosure(args.runtime_root.absolute(), args.runtime_manifest_sha256)
    run = RuntimeSupervisorCandidate(delegation, args.runtime_parent, closure=closure,
        worker_uid=args.worker_uid, worker_gid=args.worker_uid, limits=limits)
    state = getattr(args, "evidence_state", None)
    if state is not None:
        try:
            write_once(state / ("run-" + run.domain.run_id + ".json"), {
                "outer": _raw_domain(delegation), "worker": str(run.domain.path),
                "worker_identity": list(run.domain.initial.cgroup_identity), "runtime": str(run.root)})
        except BaseException:
            run.close()
            raise
    return run


def probe(run, mode, *arguments, role="producer", input_bytes=b""):
    return run.attempt(role, run.program("probe"), (mode, *arguments),
                       input_bytes=input_bytes, expected_artifact_sha256=OK)


def assert_empty(raw):
    require(raw.get("populated") is False and type(raw.get("pids_current")) is int
            and raw["pids_current"] == 0, "authentic final domain is not quiescent")


def checked_inner(value):
    require(value["kernel_domain_removed"] is True and value["private_runtime_removed"] is True,
            "dynamic runtime or kernel domain cleanup did not complete")
    raw, account = value["kernel_after_cleanup"], value["accounting"]
    assert_empty(raw)
    require(raw["run_id"] == account["run_id"] and list(raw["cgroup_identity"]) == account["cgroup_identity"],
            "inner kernel counters changed identity")
    require(raw["cpu_us"] >= account["cpu_us"] and raw["memory_peak_bytes"] >= account["memory_peak_bytes"],
            "final inner counters went backwards")
    require(value["mathematical_result"] is None, "fixture observations must never become mathematics")


def evaluate_inner(kind, value):
    """Reject wrong failures and missing measured discriminators, not just status labels."""
    checked_inner(value)
    raw, account, result, failure = (value[key] for key in
        ("kernel_after_cleanup", "accounting", "result", "failure"))
    cleanup_error = value["cleanup_error"]
    require(cleanup_error is None or (kind in {"memory", "pids", "retry"}
            and cleanup_error.get("code") == "STATIC_WATCHDOG"),
            "unexpected guard cleanup error")
    if kind in {"memory", "pids", "output", "retry"}:
        require(failure is not None and failure["code"] == "AGGREGATE_EXHAUSTED",
                "the selected resource limit was not exhausted")
        if kind == "memory":
            require(raw["memory_max_events"] > 0 or raw["oom_events"] > 0, "no real kernel memory exhaustion event")
        elif kind == "pids":
            require(raw["pids_max_events"] > 0, "no real kernel process expansion event")
        elif kind == "output":
            require(account["output_bytes"] > 1024, "combined streams did not cross the fixed ceiling")
        else:
            prior = value["details"]["after_failed_attempt"]
            require(raw["cpu_us"] > 300_000 and len(account["attempts"]) == 2
                    and account["attempts"][0]["status"] == "EXECUTION_FAILURE"
                    and account["attempts"][1]["cpu_start_us"] >= prior["cpu_us"] > 0,
                    "failed-attempt CPU did not survive the retry")
    elif kind == "orphan":
        require(failure is None and result["status"] == "EXECUTION_FAILURE"
                and result["reason"] == "DESCENDANTS_AFTER_LEADER_EXIT", "surviving descendant was not rejected")
    else:
        require(failure is None and result["status"] == "LITERAL_OBSERVED_PASS", "fixed protection fixture did not pass")
    return value


def run_inner(args, delegation, kind, publication_absent=None):
    updates = {"cpu_us": 300_000} if kind == "retry" else {}
    if kind == "output":
        updates["output_bytes"] = 1024
    run = new_supervisor(args, delegation, inner_limits(**updates))
    result = failure = cleanup_error = None
    details = {}
    try:
        if kind in {"memory", "pids", "output", "orphan", "joint_cpu"}:
            mode = {"memory": "joint-memory", "joint_cpu": "joint-cpu"}.get(kind, kind)
            result = probe(run, mode)
        elif kind == "single_cpu":
            result = probe(run, "cpu", "0.20")
        elif kind == "retry":
            first = probe(run, "failcpu", "0.20")
            require(first["status"] == "EXECUTION_FAILURE", "failed-attempt control did not fail")
            details["after_failed_attempt"] = run.domain.ledger.snapshot()
            result = probe(run, "cpu", "0.20")
        elif kind == "migration":
            result = probe(run, "migration", str(delegation / "cgroup.procs"))
        elif kind == "counter_reset":
            for role, name in zip(ROLES, ("memory.peak", "cpu.max", "pids.max")):
                result = probe(run, "reset", str(run.domain.path / name), role=role)
                require(result["status"] == "LITERAL_OBSERVED_PASS", "worker reached receiver-owned accounting")
        elif kind == "network":
            result = probe(run, "network-source", str(C_SOURCE))
            require(result["status"] == "LITERAL_OBSERVED_PASS", "network/source protection failed")
            result = probe(run, "input-exec", role="provider", input_bytes=run.program("probe").path.read_bytes())
        elif kind == "complete":
            for role in ROLES:
                require(publication_absent is None or not os.path.lexists(publication_absent),
                        "artifact appeared before all fixed stages completed")
                result = probe(run, "ok", role=role)
                require(result["status"] == "LITERAL_OBSERVED_PASS", "registered stage order fixture failed")
                require(publication_absent is None or not os.path.lexists(publication_absent),
                        "artifact appeared while the fixed stage domain remained active")
            details["sealed_stage_observation"] = run.domain.ledger.seal_observations()
        elif kind == "failed_provider":
            result = probe(run, "ok")
            require(result["status"] == "LITERAL_OBSERVED_PASS", "producer failed before the provider control")
            result = probe(run, "failcpu", "0.01", role="provider")
            require(result["status"] == "EXECUTION_FAILURE" and result["exit_code"] == 1
                    and result["reason"] is None, "provider fixture did not reach its deliberate exit-1 failure")
            raise AppError("QUALIFICATION_PROVIDER_FAILURE", "fixed provider failed; no mathematical result")
        else:
            raise ValueError("unregistered fixed receiver control")
    except AppError as exc:
        failure = {"code": exc.code, "message": str(exc)[:2000]}
        if kind == "failed_provider":
            raise
    finally:
        try:
            run.domain.kill_and_wait()
            raw = asdict(run.domain.observe())
            account = run.domain.ledger.snapshot()
        finally:
            try:
                run.close()
            except (AppError, OSError) as exc:
                cleanup_error = {"type": type(exc).__name__, "code": getattr(exc, "code", None),
                                 "message": str(exc)[:2000]}
    # This is diagnostic evidence from a trusted fixture, not an accepted result.
    return {"result": result, "failure": failure, "accounting": account,
            "kernel_after_cleanup": raw, "cleanup_error": cleanup_error,
            "kernel_domain_removed": not run.domain.path.exists(), "private_runtime_removed": not run.root.exists(),
            "details": details, "mathematical_result": None}


def decode_fixture(raw, enclosing):
    value = strict_loads(raw, max_bytes=MAX_REPORT)
    checked_inner(value)
    return value


def checked_outer(account):
    require(account["status"] == "WHOLE_PIPELINE_OBSERVED_COMPLETE_REVIEW_REQUIRED"
            and account["resource_scope"] == "RECEIVER_GUARDS_WORKERS_AND_DESCENDANTS_IN_ONE_CGROUP",
            "fixed enclosing runtime boundary was not observed")
    require(account["trusted_receiver_cpu_us"] > 0 and account["trusted_receiver_memory_peak_bytes"] > 0,
            "host controller overhead was omitted")
    require(account.get("release_authorized") is False and account.get("kernel_enforcement_verified") is False,
            "a local observation falsely promoted kernel/backend qualification")


def successful_fixture(args, kind, *, limits=None, publication=None, receiver_decode=decode_fixture):
    monitor_target = publication if publication is not None and not os.path.lexists(publication) else None
    def operation(delegation):
        value = run_inner(args, delegation, kind, publication_absent=monitor_target)
        require(monitor_target is None or not os.path.lexists(monitor_target),
                "artifact appeared before the enclosing receiver and guard were quiescent")
        value["enclosing_before_return"] = _raw_domain(delegation)
        return wire(value)
    value, account = run_contained(operation,
        delegation=args.delegation, limits=limits or outer_limits(), publication=publication,
        receiver_decode=receiver_decode)
    checked_outer(account)
    outer = value["enclosing_before_return"]
    path = Path(outer["path"])
    require(path.parent == args.delegation and path.name == "permansson-" + account["run_id"]
            and outer["cgroup_identity"] == account["cgroup_identity"] and not path.exists(),
            "completed enclosing counter domain was not removed")
    return value, account


def exception_evidence(exc):
    value = getattr(exc, "whole_run_observation", None)
    require(type(value) is dict and value.get("mathematical_result") is None,
            "failure lacks an enclosing cleanup observation")
    if "kernel_after_cleanup" in value:
        assert_empty(value["kernel_after_cleanup"])
        require(value["kernel_after_cleanup"]["run_id"] == value["accounting"]["run_id"]
                and list(value["kernel_after_cleanup"]["cgroup_identity"]) == value["accounting"]["cgroup_identity"],
                "failed enclosing counters changed identity")
    else:
        require(value.get("kernel_domain_removed") is True, "enclosing domain removal was not observed")
    require(value.get("aggregate_enforcement_qualified") is False and value.get("release_authorized") is False,
            "failed execution claimed authority")
    result = {"code": exc.code, "message": str(exc)[:2000], "observation": value}
    raw_failure = getattr(exc, "receiver_failure_bytes", None)
    if raw_failure is not None:
        failure = strict_loads(raw_failure, max_bytes=16384)
        require(type(failure) is dict and failure.get("format") == "Permansson.App.NativePipelineFailure.v2"
                and failure.get("mathematical_result") is None, "invalid contained receiver failure frame")
        result["receiver_failure"] = failure
    return result


def checked_cpu_exhaustion(failure, limit):
    require(failure["code"] in {"AGGREGATE_EXHAUSTED", "WHOLE_RUN_GUARD"},
            "CPU discriminator failed for an unrelated reason")
    evidence = failure["observation"]
    require("kernel_after_cleanup" in evidence, "CPU control lacks final authentic kernel counters")
    raw, account = evidence["kernel_after_cleanup"], evidence["accounting"]
    require(raw["run_id"] == account["run_id"] and list(raw["cgroup_identity"]) == account["cgroup_identity"],
            "enclosing CPU counter identity changed")
    require(raw["cpu_us"] + account["trusted_receiver_cpu_us"] > limit,
            "cumulative measured CPU did not exceed the whole-run limit")
    assert_empty(raw)


def expect_contained_failure(args, operation, *, limits, publication=None, receiver_decode=None):
    try:
        run_contained(operation, delegation=args.delegation, limits=limits,
                      publication=publication, receiver_decode=receiver_decode)
    except AppError as exc:
        value = exception_evidence(exc)
    else:
        raise ValueError("negative control returned an apparently successful result")
    require(publication is None or not os.path.lexists(publication), "a failed run published an output directory")
    return value


def _raw_domain(path):
    """Read authentic counters only through a retained real cgroup2 descriptor."""
    fd = CgroupBudgetDomain._open_sealed_directory(path)
    try:
        CgroupBudgetDomain._require_cgroup2(fd)
        info = os.fstat(fd)
        cpu = dict(line.split() for line in CgroupBudgetDomain._read_at(fd, "cpu.stat").splitlines())
        events = dict(line.split() for line in CgroupBudgetDomain._read_at(fd, "cgroup.events").splitlines())
        return {"path": str(path), "cgroup_identity": [info.st_dev, info.st_ino],
                "cpu_us": int(cpu["usage_usec"]), "populated": events["populated"] == "1",
                "pids_current": int(CgroupBudgetDomain._read_at(fd, "pids.current")),
                "pids": [int(p) for p in CgroupBudgetDomain._read_at(fd, "cgroup.procs").split()]}
    finally:
        os.close(fd)


def nested_operation(args, state, delegation):
    first = run_inner(args, delegation, "single_cpu")
    checked_inner(first)
    require(first["failure"] is None and first["result"]["status"] == "LITERAL_OBSERVED_PASS",
            "first nested budget did not complete")
    write_once(state / "first.json", {"first": first, "outer": _raw_domain(delegation)})
    run = new_supervisor(args, delegation, inner_limits())
    try:
        write_once(state / "second.json", {"run_id": run.domain.run_id,
            "cgroup_identity": list(run.domain.initial.cgroup_identity), "outer": _raw_domain(delegation)})
        probe(run, "cpu", "0.20")
    finally:
        run.close()
    return b"UNEXPECTED_NESTED_BUDGET_SUCCESS"


def trusted_cpu_operation(args, state, delegation):
    first = run_inner(args, delegation, "complete")
    checked_inner(first)
    write_once(state / "first.json", {"first": first, "outer": _raw_domain(delegation)})
    start = time.process_time_ns()
    while time.process_time_ns() - start < 600_000_000:
        pass  # Deliberate fixed receiver CPU, inside the enclosing domain.
    return b"UNEXPECTED_UNCHARGED_RECEIVER_SUCCESS"


def ordinary_case(args, control_id, state):
    kind = CONTROLS[control_id][1]
    if kind == "joint_cpu":
        baselines = []
        for _ in range(2):
            value, account = successful_fixture(args, "single_cpu", limits=outer_limits(cpu_us=CPU_LIMIT))
            evaluate_inner("single_cpu", value)
            require(account["total_cpu_us"] <= CPU_LIMIT, "individual worker was not below the selected limit")
            baselines.append({"inner": value, "outer": account})
        failure = expect_contained_failure(args, lambda delegation: wire(run_inner(args, delegation, "joint_cpu")),
            limits=outer_limits(cpu_us=CPU_LIMIT), publication=state / "forbidden-publication")
        checked_cpu_exhaustion(failure, CPU_LIMIT)
        details = {"individual_baselines": baselines, "joint_failure": failure, "cpu_limit_us": CPU_LIMIT}
    elif kind in {"nested_reset", "trusted_cpu"}:
        operation = nested_operation if kind == "nested_reset" else trusted_cpu_operation
        failure = expect_contained_failure(args, lambda delegation: operation(args, state, delegation),
            limits=outer_limits(cpu_us=CPU_LIMIT), publication=state / "forbidden-publication")
        checked_cpu_exhaustion(failure, CPU_LIMIT)
        first = read_json(state / "first.json")
        require(first["outer"]["cpu_us"] < CPU_LIMIT, "first stage already exceeded the outer CPU budget")
        details = {"before": first, "failure": failure, "cpu_limit_us": CPU_LIMIT}
        if kind == "nested_reset":
            second = read_json(state / "second.json")
            require(second["run_id"] != first["first"]["accounting"]["run_id"]
                    and second["cgroup_identity"] != first["first"]["accounting"]["cgroup_identity"],
                    "fixture did not create a genuinely fresh nested worker budget")
            final = failure["observation"]["kernel_after_cleanup"]
            require(second["outer"]["cgroup_identity"] == first["outer"]["cgroup_identity"] == list(final["cgroup_identity"])
                    and final["cpu_us"] > first["outer"]["cpu_us"] + 50_000,
                    "fresh nested budget did not retain and extend the same outer CPU counters")
            details["second"] = second
    elif kind == "publication":
        target = state / "published"
        require(not target.exists(), "publication target was not fresh")
        value, account = successful_fixture(args, "complete", publication=target)
        evaluate_inner("complete", value)
        require(value["details"]["sealed_stage_observation"]["status"] == "OBSERVATIONS_COMPLETE_NOT_ENFORCEMENT",
                "publication preceded the complete ordered stage ledger")
        raw = (target / "pipeline.json").read_bytes()
        require(sha256(raw).hexdigest() == account["result_sha256"] and read_json(target / "pipeline.json") == value,
                "atomic publication differs from the checked receiver bytes")
        # A second otherwise successful run must leave the existing target intact.
        try:
            successful_fixture(args, "complete", publication=target)
        except AppError as exc:
            require(exc.code == "WHOLE_RUN_PUBLICATION", "unexpected no-replace publication rejection")
            failure = exception_evidence(exc)
        else:
            raise ValueError("a second run replaced an existing publication")
        require((target / "pipeline.json").read_bytes() == raw, "a rejected publication changed the original bytes")
        details = {"inner": value, "outer": account, "published_sha256": sha256(raw).hexdigest(),
                   "no_replace_failure": failure}
    elif kind in {"failed_publication", "decode_publication"}:
        def rejecting_decode(raw, enclosing):
            decode_fixture(raw, enclosing)
            raise AppError("QUALIFICATION_DECODE_FAILURE", "fixed final receiver rejected the envelope")
        failure = expect_contained_failure(args,
            lambda delegation: wire(run_inner(args, delegation, "failed_provider" if kind == "failed_publication" else "complete")),
            limits=outer_limits(), publication=state / "forbidden-publication",
            receiver_decode=rejecting_decode if kind == "decode_publication" else decode_fixture)
        require(failure["code"] == ("PIPELINE_EXECUTION" if kind == "failed_publication" else "QUALIFICATION_DECODE_FAILURE"),
                "publication rejection was not caused by the selected failing stage")
        if kind == "failed_publication":
            require(failure.get("receiver_failure", {}).get("code") == "QUALIFICATION_PROVIDER_FAILURE",
                    "unrelated receiver failure cannot satisfy deliberate provider failure")
        details = {"failure": failure}
    else:
        try:
            value, account = successful_fixture(args, kind)
        except AppError as exc:
            # memory.events (and on configured kernels pids.events) propagate
            # to ancestors. The enclosing guard may win the kill race. Require
            # the same real event and full outer cleanup; never treat an
            # unrelated loader/setup failure as the requested discriminator.
            require(kind in {"memory", "pids"}, "ordinary fixed control failed before observation")
            failure = exception_evidence(exc)
            require(failure["code"] in {"AGGREGATE_EXHAUSTED", "WHOLE_RUN_GUARD"},
                    "unexpected nested-resource failure")
            raw = failure["observation"]["kernel_after_cleanup"]
            require(raw["pids_max_events"] > 0 if kind == "pids" else
                    raw["memory_max_events"] > 0 or raw["oom_events"] > 0,
                    "enclosing guard did not observe the selected kernel exhaustion event")
            details = {"outer_failure": failure}
        else:
            evaluate_inner(kind, value)
            details = {"inner": value, "outer": account}
    return {"status": PASS, "details": details, "mathematical_result": None, **AUTHORITY}


def _ready(args, state, delegation, run, started_ns):
    outer = _raw_domain(delegation)
    guards = []
    for path in delegation.iterdir():
        if path.is_dir() and path != run.domain.path:
            observed = _raw_domain(path)
            if os.getpid() not in observed["pids"]:
                guards.extend((pid, observed) for pid in observed["pids"])
    require(len(guards) == 1, "cannot identify the one enclosing lifetime guard")
    write_once(state / "ready.staging", {"outer": outer, "worker": str(run.domain.path),
        "worker_identity": list(run.domain.initial.cgroup_identity), "runtime": str(run.root),
        "receiver_pid": os.getpid(), "outer_guard_pid": guards[0][0], "outer_guard_domain": guards[0][1],
        "host_call_started_ns": started_ns})
    os.replace(state / "ready.staging", state / "ready.json")


def kill_observed_guard(ready):
    # The guard is a sibling, so a numeric PID could be recycled after its
    # parent reaps it. A pidfd plus a fresh cgroup identity/membership check
    # binds this destructive control to the observed guard alone.
    fd = os.pidfd_open(ready["outer_guard_pid"], 0)
    try:
        expected = ready["outer_guard_domain"]
        observed = _raw_domain(Path(expected["path"]))
        require(observed["cgroup_identity"] == expected["cgroup_identity"]
                and observed["pids"] == [ready["outer_guard_pid"]], "enclosing guard changed identity or membership")
        signal.pidfd_send_signal(fd, signal.SIGKILL)
    finally:
        os.close(fd)


def lifecycle_child(args):
    started_ns = time.monotonic_ns()
    def operation(delegation):
        run = new_supervisor(args, delegation, inner_limits(wall_ns=25_000_000_000))
        try:
            _ready(args, args.state, delegation, run, started_ns)
            result = probe(run, "sleep-descendants")
            raise ValueError("sleeping descendants unexpectedly completed: " + str(result["status"]))
        finally:
            run.close()
    try:
        run_contained(operation, delegation=args.delegation,
            limits=outer_limits(wall_ns=LIFETIME_WALL_NS), cancellation_fd=args.cancel_fd,
            publication=args.state / "forbidden-publication")
    except AppError as exc:
        print(wire({"failure": exception_evidence(exc), "mathematical_result": None}).decode(), end="", flush=True)
        return 0
    raise ValueError("lifecycle control returned a result")


def valid_outer(args, ready):
    path = Path(ready["outer"]["path"])
    require(path.parent == args.delegation and re.fullmatch(r"permansson-[0-9a-f]{32}", path.name),
            "lifecycle evidence is not this harness's enclosing domain")
    observed = _raw_domain(path)
    require(observed["cgroup_identity"] == ready["outer"]["cgroup_identity"], "enclosing identity was replaced")
    worker = Path(ready["worker"])
    require(worker.parent == path and re.fullmatch(r"permansson-[0-9a-f]{32}", worker.name),
            "lifecycle worker escaped its enclosing domain")
    require(_raw_domain(worker)["cgroup_identity"] == ready["worker_identity"], "worker identity was replaced")
    return path, worker


def detached_identities(processes):
    pids = {value["pid"] for value in processes}
    detached = [value for value in processes if value["session"] == value["pid"]
        and value["process_group"] == value["pid"] and value["state"] not in {"Z", "X"}
        and value["ppid"] in pids]
    if len(detached) != 2 or detached[0]["ppid"] != detached[1]["ppid"]:
        return []
    leader = detached[0]["ppid"]
    return detached if any(value["pid"] == leader and value["state"] not in {"Z", "X"} for value in processes) else []


def observe_detached_workers(pids, worker_uid):
    processes = []
    for pid in pids:
        try:
            raw = Path(f"/proc/{pid}/stat").read_text()
            status = Path(f"/proc/{pid}/status").read_text()
        except FileNotFoundError:
            return []
        require(len(raw) <= 8192 and len(status) <= 16384, "unbounded process identity record")
        close = raw.rfind(")")
        fields = raw[close + 2:].split()
        require(close > 0 and len(fields) >= 20, "invalid live process identity")
        uids = next((line.split()[1:] for line in status.splitlines() if line.startswith("Uid:")), [])
        require(uids == [str(worker_uid)] * 4, "worker process changed its dedicated identity")
        processes.append({"pid": pid, "state": fields[0], "ppid": int(fields[1]),
            "process_group": int(fields[2]), "session": int(fields[3]), "start_ticks": int(fields[19])})
    return detached_identities(processes)


def interruption_deadline(kind, started_ns, now):
    wall_deadline = started_ns / 1_000_000_000 + LIFETIME_WALL_NS / 1_000_000_000
    if kind == "stop":
        return wall_deadline + 3
    # A missing lifetime pipe must not be rescued by the later wall cutoff.
    # Observe live-task termination promptly, before that independent limit;
    # releasing zombie PID charges is checked separately after host reaping.
    deadline = min(now + 2, wall_deadline - 0.05)
    require(deadline > now + 0.25, "lifecycle setup left insufficient time to discriminate lifetime from wall cleanup")
    return deadline


def check_quiescence_time(observed_ns, deadline):
    require(observed_ns <= int(deadline * 1_000_000_000),
            "quiescence was observed after the selected lifetime deadline")


def cleanup_abandoned(args, ready):
    """Trusted cleanup is restricted to this fresh observed run, never provisioning."""
    path = Path(ready["outer"]["path"])
    require(path.parent == args.delegation and re.fullmatch(r"permansson-[0-9a-f]{32}", path.name),
            "refusing cleanup outside the observed enclosing run")
    if path.exists():
        observed = _raw_domain(path)
        require(observed["cgroup_identity"] == ready["outer"]["cgroup_identity"], "cleanup domain identity changed")
        if observed["populated"] or observed["pids_current"]:
            # This is emergency fixture cleanup after a FAILED control. The
            # pass decision above already required independent quiescence.
            fd = CgroupBudgetDomain._open_sealed_directory(path)
            try:
                CgroupBudgetDomain._require_cgroup2(fd)
                kill = os.open("cgroup.kill", os.O_WRONLY | os.O_CLOEXEC | os.O_NOFOLLOW, dir_fd=fd)
                try:
                    require(os.write(kill, b"1\n") == 2, "incomplete emergency fixture kill")
                finally:
                    os.close(kill)
            finally:
                os.close(fd)
            deadline = time.monotonic() + 5
            while time.monotonic() < deadline:
                observed = _raw_domain(path)
                if not observed["populated"] and observed["pids_current"] == 0:
                    break
                time.sleep(0.01)
        assert_empty(observed)
        directories = []
        for parent, children, _ in os.walk(path):
            require(len(directories) <= 32 and len(Path(parent).relative_to(path).parts) <= 3,
                    "unexpected cgroup cleanup topology")
            directories.append(Path(parent))
        for directory in reversed(directories):
            assert_empty(_raw_domain(directory))
            directory.rmdir()
    runtime = Path(ready["runtime"])
    require(runtime.parent == args.runtime_parent and re.fullmatch(r"run-[0-9a-f]{32}", runtime.name),
            "refusing cleanup outside the observed private snapshot")
    if runtime.exists():
        require(runtime == runtime.resolve() and runtime.stat().st_uid == 0, "private snapshot changed ownership or path")
        runtime.chmod(0o700)
        for parent, directories, _ in os.walk(runtime):
            for name in directories:
                (Path(parent) / name).chmod(0o700)
        shutil.rmtree(runtime)


def lifecycle_case(args, control_id, state):
    kind = CONTROLS[control_id][1]
    read_fd, write_fd = os.pipe2(os.O_CLOEXEC)
    command = [sys.executable, "-B", str(Path(__file__).absolute()), "--run", "--child-control", control_id,
        "--state", str(state), "--cancel-fd", str(read_fd), "--delegation", str(args.delegation),
        "--runtime-parent", str(args.runtime_parent), "--runtime-root", str(args.runtime_root),
        "--runtime-manifest-sha256", args.runtime_manifest_sha256, "--worker-uid", str(args.worker_uid)]
    proc = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            pass_fds=(read_fd,), start_new_session=True, cwd=ROOT)
    os.close(read_fd)
    ready = final = None
    try:
        deadline = time.monotonic() + 8
        while time.monotonic() < deadline:
            if (state / "ready.json").exists():
                ready = read_json(state / "ready.json")
                break
            require(proc.poll() is None, "lifecycle fixture failed before readiness")
            time.sleep(0.01)
        require(ready is not None, "lifecycle receiver readiness timeout")
        path, worker = valid_outer(args, ready)
        deadline = time.monotonic() + 3
        while time.monotonic() < deadline:
            observed_workers = _raw_domain(worker)
            detached = (observe_detached_workers(observed_workers["pids"], args.worker_uid)
                        if len(observed_workers["pids"]) >= 3 else [])
            if len(observed_workers["pids"]) >= 3 and len(detached) == 2:
                break
            require(proc.poll() is None, "lifecycle fixture exited before descendants started")
            time.sleep(0.005)
        else:
            raise ValueError("two actual post-setsid descendants were not observed")
        triggered = time.monotonic()
        deadline = interruption_deadline(kind, ready["host_call_started_ns"], triggered)
        if kind == "cancel":
            os.write(write_fd, b"C")
        elif kind == "death":
            proc.kill()
        elif kind == "stop":
            os.kill(proc.pid, signal.SIGSTOP)
        else:
            kill_observed_guard(ready)
        while time.monotonic() < deadline:
            if not path.exists():
                quiescence_ns = time.monotonic_ns()
                check_quiescence_time(quiescence_ns, deadline)
                final = {"kernel_domain_removed": True}
                break
            observed = _raw_domain(path)
            require(observed["cgroup_identity"] == ready["outer"]["cgroup_identity"], "lifetime domain changed identity")
            # Reaping can release zombie charges after live-task termination.
            if not observed["populated"]:
                quiescence_ns = time.monotonic_ns()
                check_quiescence_time(quiescence_ns, deadline)
                final = observed
                break
            time.sleep(0.01)
        require(final is not None, "lifetime guard/cancellation left descendants alive")
        elapsed_ns = quiescence_ns - ready["host_call_started_ns"]
        if kind == "stop":
            os.kill(proc.pid, signal.SIGCONT)
        stdout, stderr = proc.communicate(timeout=8)
        require(len(stdout) <= MAX_REPORT and len(stderr) <= 16384, "lifecycle diagnostics exceeded bound")
        if path.exists():
            reap_deadline = time.monotonic() + 5
            while time.monotonic() < reap_deadline:
                final = _raw_domain(path)
                if not final["populated"] and final["pids_current"] == 0:
                    break
                time.sleep(0.01)
            assert_empty(final)
        require(not os.path.lexists(state / "forbidden-publication"), "interrupted run published output")
        result = None
        if kind == "death":
            require(proc.returncode == -signal.SIGKILL, "host-death control did not kill its actual host")
        else:
            require(proc.returncode == 0, "lifecycle child failed without a checked rejection observation")
            result = strict_loads(stdout, max_bytes=MAX_REPORT)
            allowed = {"cancel": {"WHOLE_RUN_CANCELLED"}, "guard_death": {"WHOLE_RUN_GUARD"},
                       "stop": {"AGGREGATE_EXHAUSTED", "WHOLE_RUN_GUARD"}}
            require(result["failure"]["code"] in allowed[kind] and result["mathematical_result"] is None,
                    "wrong lifecycle rejection or apparent mathematical result")
            if kind == "stop":
                # The stopped host cannot refresh its own ledger until resume.
                # This independent harness clock records the real deadline at
                # which the guard emptied the enclosing domain.
                require(elapsed_ns >= LIFETIME_WALL_NS, "stopped-host wall deadline was not actually reached")
        return {"status": PASS, "ready": ready, "workers_before_interrupt": observed_workers,
            "detached_descendants_before_interrupt": detached, "elapsed_at_quiescence_ns": elapsed_ns,
            "quiescence_observed_monotonic_ns": quiescence_ns,
            "kernel_after_cleanup": final, "receiver_exit_code": proc.returncode,
            "receiver_result": result, "receiver_stderr": stderr.decode("utf-8", "replace"),
            "mathematical_result": None, **AUTHORITY}
    finally:
        os.close(write_fd)
        if proc.poll() is None:
            try:
                os.kill(proc.pid, signal.SIGCONT)
            except ProcessLookupError:
                pass
            proc.kill()
            proc.communicate(timeout=8)
        if ready is not None:
            cleanup_abandoned(args, ready)


def run_control(args, control_id):
    require(control_id in CONTROLS, "unregistered qualification control")
    state = args.runtime_parent / ("qualification-" + secrets.token_hex(16))
    state.mkdir(mode=0o700)
    args.evidence_state = state
    # Retain this small private evidence directory for failed-host diagnosis;
    # no provider controls its path or contents.
    try:
        if CONTROLS[control_id][1] in LIFECYCLE:
            result = lifecycle_case(args, control_id, state)
        else:
            result = ordinary_case(args, control_id, state)
    finally:
        for path in state.glob("run-*.json"):
            cleanup_abandoned(args, read_json(path))
    result["evidence_directory"] = str(state)
    return result


def report_for(preflight_result):
    return {"format": FORMAT, "status": "BLOCKED_KERNEL_QUALIFICATION",
        "scope": "ENCLOSING_RECEIVER_AND_DYNAMIC_FIXTURE_RUNTIME_NOT_PROVIDER_OR_BACKEND_ADMISSION",
        "preflight": preflight_result, "controls": {key: {"description": value[0], "status": "NOT_EXECUTED"}
            for key, value in CONTROLS.items()}, "fixture_source_sha256": sha256(C_SOURCE.read_bytes()).hexdigest(),
        "independent_backend_review": "REQUIRED", "registered_provider_qualification": "SEPARATE_EXACT_PROVISION_RUN_REQUIRED",
        "mathematical_result": None, **AUTHORITY}


def execute(args, save):
    observed = preflight(args)
    report = report_for(observed)
    save(report)
    if not observed["eligible_for_explicit_runtime_probe"] or not args.run:
        if observed["eligible_for_explicit_runtime_probe"]:
            report["status"] = "PREFLIGHT_ONLY_NOT_EXECUTED"
        save(report)
        return report
    from verification.research.xcomp.backend_review_v2 import context
    report["execution_context"] = context(args, observed["runtime"]["probe_sha256"])
    for control_id in CONTROLS:
        try:
            value = run_control(args, control_id)
        except Exception as exc:
            value = {"status": "FAIL", "exception_type": type(exc).__name__, "message": str(exc)[:3000],
                     "mathematical_result": None, **AUTHORITY}
        report["controls"][control_id].update(value)
        save(report)
    require(report["execution_context"] == context(args, observed["runtime"]["probe_sha256"]),
            "runtime observation context changed")
    report["status"] = ("LOCAL_RUNTIME_PIPELINE_CONTROLS_OBSERVED_REVIEW_REQUIRED"
        if all(value["status"] == PASS for value in report["controls"].values()) else "RUNTIME_PIPELINE_KERNEL_CONTROLS_FAILED")
    save(report)
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--delegation", type=Path, default=Path("/sys/fs/cgroup/permansson-receiver"))
    parser.add_argument("--runtime-parent", type=Path, default=Path("/var/lib/permansson/runtime-qualification"))
    parser.add_argument("--runtime-root", type=Path)
    parser.add_argument("--runtime-manifest-sha256")
    parser.add_argument("--worker-uid", type=int, default=65536)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--child-control", choices=tuple(key for key, row in CONTROLS.items() if row[1] in LIFECYCLE), help=argparse.SUPPRESS)
    parser.add_argument("--state", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--cancel-fd", type=int, help=argparse.SUPPRESS)
    args = parser.parse_args(argv)
    for name in ("delegation", "runtime_parent", "runtime_root", "output", "state"):
        path = getattr(args, name)
        if path is not None:
            setattr(args, name, path.absolute())
    if args.child_control is not None:
        require(args.run and args.state is not None and args.cancel_fd is not None,
                "explicit internal lifecycle invocation required")
        observed = preflight(args)
        require(observed["eligible_for_explicit_runtime_probe"], "lifecycle child lacks real privileged preflight")
        require(args.state.parent == args.runtime_parent and args.state.name.startswith("qualification-"),
                "unexpected lifecycle evidence directory")
        args.evidence_state = args.state
        return lifecycle_child(args)
    require(args.output is not None and not os.path.lexists(args.output), "fresh --output path is required")
    write_once(args.output, {"format": FORMAT, "status": "INITIALIZING_NOT_QUALIFIED", **AUTHORITY})
    def save(report):
        temporary = args.output.with_name(args.output.name + "." + secrets.token_hex(8) + ".tmp")
        write_once(temporary, report)
        os.replace(temporary, args.output)
    report = execute(args, save)
    print(json.dumps({"status": report["status"], "executed_controls": sum(
        row["status"] != "NOT_EXECUTED" for row in report["controls"].values()), **AUTHORITY}, sort_keys=True))
    return 0 if report["status"] == "LOCAL_RUNTIME_PIPELINE_CONTROLS_OBSERVED_REVIEW_REQUIRED" else 2


if __name__ == "__main__":
    raise SystemExit(main())
