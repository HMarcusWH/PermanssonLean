"""Receiver-controlled review of aggregate containment for XCOMP candidate runs.

The public application never imports this verifier. An administrator installs
the independent review snapshot outside every checkout. A run freezes and
rechecks the same decision, host, code, reports and operational provision.
"""
from __future__ import annotations

from hashlib import file_digest
import os
from pathlib import Path
import platform
import re
import stat
import sys
import time

from . import qualify_v2 as q
from permansson_app.errors import AppError
from permansson_app.federation.origin import verify_signature
from permansson_app.federation.platform_contract_v2 import REQUIRED_KERNEL_CONTROLS, inspect_platform
from permansson_app.strict_json import strict_loads

STORE = Path("/etc/permansson/xcomp-aggregate-v2")
BACKEND = "registered-pipeline-whole-run-linux-x86_64-v2"
APPROVED = "REVIEWED_CANDIDATE_BACKEND_ONLY"
DAY = 86400
STATIC_EXTRA = "stopped_supervisor_wall_budget"
STATIC_LIFECYCLE = {STATIC_EXTRA, "cancellation_kills_all_descendants",
                    "supervisor_death_kills_all_descendants"}
need = q.require


def _read(name):
    """Use the receiver directory, never a plan, request or environment path."""
    from permansson_app.federation.worker_supervisor_v2 import CgroupBudgetDomain
    parent = CgroupBudgetDomain._open_sealed_directory(STORE)
    try:
        fd = os.open(name, os.O_NOFOLLOW | os.O_CLOEXEC | os.O_RDONLY | os.O_NONBLOCK, dir_fd=parent)
        with os.fdopen(fd, "rb") as stream:
            meta = os.fstat(fd)
            limit = 512 * 1024 if name in ("static.json", "runtime.json") else 16384
            need(stat.S_ISREG(meta.st_mode) and meta.st_nlink == 1 and meta.st_uid == 0
                 and not meta.st_mode & 0o022 and 0 < meta.st_size <= limit, "untrusted backend file")
            raw = stream.read(limit + 1)
            need(len(raw) == meta.st_size, "backend file changed during read")
            return raw, strict_loads(raw, max_bytes=limit)
    finally:
        os.close(parent)


def _directory(path):
    from permansson_app.federation.worker_supervisor_v2 import CgroupBudgetDomain
    path = Path(path)
    need(path.is_absolute() and path.resolve(strict=True) == path, "noncanonical host directory")
    fd = CgroupBudgetDomain._open_sealed_directory(path)
    try:
        st = os.fstat(fd)
        return {"path": str(path), "device": st.st_dev, "inode": st.st_ino}
    finally:
        os.close(fd)


def _host():
    with Path("/proc/self/exe").open("rb") as file:
        executable = file_digest(file, "sha256").hexdigest()
    return {"boot_sha256": q.digest(Path("/proc/sys/kernel/random/boot_id").read_bytes()),
            "kernel": platform.release(), "kernel_build": platform.version(),
            "namespaces": {key: os.readlink("/proc/self/ns/" + key)
                           for key in ("user", "mnt", "pid", "cgroup")},
            "python_sha256": executable, "platform": inspect_platform()}


def context(args, probe_sha256):
    """Called by the two standalone harnesses only during actual executions."""
    source = q.source_snapshot()
    need(source["clean"], "kernel observation requires a clean committed source")
    return {"source": source, "host": _host(), "delegation": _directory(args.delegation),
            "runtime_parent": _directory(args.runtime_parent), "worker_uid": args.worker_uid,
            "probe_sha256": probe_sha256}


def _sha(value):
    need(type(value) is str and re.fullmatch("[0-9a-f]{64}", value), "invalid SHA-256")
    return value


def _no_authority(row):
    from permansson_app.federation.static_supervisor_candidate_v2 import AUTHORITY
    need(all(row[k] is False for k in AUTHORITY), "fixture cannot carry authority")


def _dynamic(row, kind):
    from verification.research import runtime_pipeline_kernel_qualification_v2 as h
    if kind in h.LIFECYCLE:
        need(len(row["detached_descendants_before_interrupt"]) == 2 and
             row["elapsed_at_quiescence_ns"] > 0, "missing lifecycle observation")
        final = row["kernel_after_cleanup"]
        need(final.get("kernel_domain_removed") is True or final.get("populated") is False,
             "lifecycle domain still active")
        if kind == "death":
            need(row["receiver_exit_code"] == -9, "wrong host interruption")
        else:
            expected = {"cancel": ("WHOLE_RUN_CANCELLED",), "guard_death": ("WHOLE_RUN_GUARD",),
                        "stop": ("AGGREGATE_EXHAUSTED", "WHOLE_RUN_GUARD")}
            need(row["receiver_exit_code"] == 0 and
                 row["receiver_result"]["failure"]["code"] in expected[kind], "wrong lifecycle failure")
            if kind == "stop":
                need(row["elapsed_at_quiescence_ns"] >= h.LIFETIME_WALL_NS, "wall ceiling not reached")
        return
    details = row["details"]
    if kind == "joint_cpu":
        baselines = details["individual_baselines"]
        need(len(baselines) == 2 and details["cpu_limit_us"] == h.CPU_LIMIT, "joint CPU baseline missing")
        for sample in baselines:
            h.evaluate_inner("single_cpu", sample["inner"])
            h.checked_outer(sample["outer"])
            need(sample["outer"]["total_cpu_us"] <= h.CPU_LIMIT, "individual CPU already exhausted")
        need(baselines[0]["outer"]["run_id"] != baselines[1]["outer"]["run_id"], "reused CPU baseline")
        h.checked_cpu_exhaustion(details["joint_failure"], h.CPU_LIMIT)
    elif kind in ("nested_reset", "trusted_cpu"):
        h.checked_cpu_exhaustion(details["failure"], h.CPU_LIMIT)
        first = details["before"]
        need(details["cpu_limit_us"] == h.CPU_LIMIT and first["outer"]["cpu_us"] < h.CPU_LIMIT,
             "first stage already exhausted")
        if kind == "nested_reset":
            second = details["second"]
            final = details["failure"]["observation"]["kernel_after_cleanup"]
            need(second["run_id"] != first["first"]["accounting"]["run_id"]
                 and second["cgroup_identity"] != first["first"]["accounting"]["cgroup_identity"]
                 and second["outer"]["cgroup_identity"] == first["outer"]["cgroup_identity"] == final["cgroup_identity"]
                 and final["cpu_us"] > first["outer"]["cpu_us"] + 50_000, "nested counter evidence differs")
    elif kind in ("failed_publication", "decode_publication"):
        failure = details["failure"]
        if kind == "failed_publication":
            need(failure["code"] == "PIPELINE_EXECUTION" and
                 failure["receiver_failure"]["code"] == "QUALIFICATION_PROVIDER_FAILURE", "provider failure missing")
        else:
            need(failure["code"] == "QUALIFICATION_DECODE_FAILURE", "decode failure missing")
    elif "outer_failure" in details:
        failure = details["outer_failure"]
        raw = failure["observation"]["kernel_after_cleanup"]
        h.assert_empty(raw)
        need(failure["code"] in ("AGGREGATE_EXHAUSTED", "WHOLE_RUN_GUARD") and
             ((kind == "pids" and raw["pids_max_events"] > 0) or
              (kind == "memory" and max(raw["memory_max_events"], raw["oom_events"]) > 0)),
             "unrelated outer failure")
    else:
        h.evaluate_inner("complete" if kind == "publication" else kind, details["inner"])
        h.checked_outer(details["outer"])
        if kind == "publication":
            need(details["no_replace_failure"]["code"] == "WHOLE_RUN_PUBLICATION" and
                 _sha(details["published_sha256"]) == details["outer"]["result_sha256"],
                 "invalid publication evidence")


def _check_reports(static, runtime):
    from verification.research import runtime_pipeline_kernel_qualification_v2 as h
    from verification.research.static_supervisor_kernel_qualification_v2 import check_ordinary_observation
    need(static["format"] == "Permansson.StaticKernelCandidateObservation.v2" and
         static["status"] == "LOCAL_STATIC_KERNEL_CONTROLS_OBSERVED_REVIEW_REQUIRED" and
         set(static["controls"]) == set(REQUIRED_KERNEL_CONTROLS) and
         set(static["supplemental"]) == {STATIC_EXTRA}, "static matrix incomplete")
    need(runtime["format"] == h.FORMAT and
         runtime["status"] == "LOCAL_RUNTIME_PIPELINE_CONTROLS_OBSERVED_REVIEW_REQUIRED" and
         runtime["mathematical_result"] is None and set(runtime["controls"]) == set(h.CONTROLS),
         "runtime matrix incomplete")
    run_ids = set()
    for key, row in {**static["controls"], **static["supplemental"]}.items():
        _no_authority(row)
        need(row["status"] == "OBSERVED_PASS_STATIC_SCOPE_ONLY", "static control incomplete")
        if key in STATIC_LIFECYCLE:
            need(row["ready"]["cgroup"] and row["receiver_exit_code"] ==
                 (-9 if key == "supervisor_death_kills_all_descendants" else 0), "static lifecycle incomplete")
        else:
            run_id = row["accounting"]["run_id"]
            need(type(run_id) is str and re.fullmatch("[a-f0-9]{32}", run_id) and run_id not in run_ids,
                 "missing or repeated static ledger")
            run_ids.add(run_id)
            check_ordinary_observation(key, row)
    for key, (description, kind) in h.CONTROLS.items():
        row = runtime["controls"][key]
        _no_authority(row)
        need(row["status"] == h.PASS and row["description"] == description and
             row["mathematical_result"] is None and row["evidence_directory"], "runtime control incomplete")
        _dynamic(row, kind)


def _scope(data, tuples, reports):
    from verification.research.runtime_pipeline_kernel_qualification_v2 import C_SOURCE
    from permansson_app.federation.registered_pipeline_v2 import load_provision
    host = _host()
    platform_now = host["platform"]
    need(platform_now["system"] == "Linux" and platform_now["machine"] == "x86_64" and
         platform_now["euid"] == 0 and platform_now["cgroup2_mounted"] is True and
         {"cpu", "memory", "pids"} <= set(platform_now["controllers_observed"]), "unsupported receiver")
    static, runtime = (item[1] for item in reports)
    _check_reports(static, runtime)
    for key, report in (("static", static), ("runtime", runtime)):
        _no_authority(report)
        observed = report["execution_context"]
        flight = report["preflight"]
        need(flight["eligible_for_explicit_" + key + "_probe"] is True and flight["reasons"] == [] and
             q.digest(flight["platform"]) == q.digest(platform_now) and
             report["fixture_source_sha256"] == q.digest(C_SOURCE.read_bytes()), "stale fixture preflight")
        need(q.digest(observed["source"]) == q.digest(data["source"]) and
             q.digest(observed["host"]) == q.digest(host) and
             observed["delegation"] == _directory(observed["delegation"]["path"]) and
             observed["runtime_parent"] == _directory(observed["runtime_parent"]["path"]) and
             type(observed["worker_uid"]) is int and observed["worker_uid"] >= 65536,
             "fixture source, host or provision changed")
        _sha(observed["probe_sha256"])
    dynamic = runtime["execution_context"]
    fixture = runtime["preflight"]["runtime"]
    need(fixture["probe_sha256"] == dynamic["probe_sha256"] and
         fixture["fixture_source_sha256"] == runtime["fixture_source_sha256"] and
         _sha(fixture["manifest_sha256"]) and _sha(fixture["closure_sha256"]), "wrong fixture closure")
    need(all(static["execution_context"][k] == dynamic[k] for k in ("delegation", "worker_uid")),
         "inconsistent fixture host")
    plan = data["execution_plan"]
    # CT consumes the required exp-v2 pipeline. All other aggregate tuples have
    # their own operator-selected native provision. Its full bytes include the
    # runtime and installation pins that the registered adapter verifies live.
    for identifier in tuples:
        key = ("exp-v2" if identifier == "ct-interval-v2" else identifier) + ":native:provision"
        item = plan["inputs"][key]
        provision = load_provision(Path(item["path"]), _sha(item["sha256"]))
        need(_directory(provision.delegation) == dynamic["delegation"] and
             _directory(provision.runtime_parent) == dynamic["runtime_parent"] and
             provision.worker_uid == provision.worker_gid == dynamic["worker_uid"],
             "untested provider delegation, identity or runtime parent")
    return {"backend": BACKEND, "repository": data["source"]["repository"],
            "commit": data["source"]["commit"], "tree": data["source"]["tree"],
            "host_sha256": q.digest(host), "plan_binding_sha256": q.digest(plan),
            "tuples": tuples, "provider_sources_sha256": q.digest(data["provider_sources"]),
            "static_sha256": q.digest(reports[0][0]), "runtime_sha256": q.digest(reports[1][0])}


def _verify(policy, envelope, scope, now):
    need(type(policy) is dict and set(policy) == {
        "format", "public_key", "key_id", "reviewer_id", "source_author_ids", "independence_reviewed",
        "key_revoked", "latest_review_id", "revoked_review_ids", "scope_sha256", "issued_at", "expires_at"
    } and policy["format"] == "Permansson.XComp.BackendPolicy.v2", "invalid policy")
    need(type(envelope) is dict and set(envelope) == {"statement", "signature"}, "bad envelope")
    statement = envelope["statement"]
    need(type(statement) is dict and set(statement) == {
        "format", "key_id", "reviewer_id", "review_id", "scope", "decision", "issued_at", "expires_at"
    } and statement["format"] == "Permansson.XComp.BackendReview.v2" and
         statement["decision"] == "APPROVE_CANDIDATE_ONLY", "invalid review")
    authors, revoked = policy["source_author_ids"], policy["revoked_review_ids"]
    need(type(authors) is list and 1 <= len(authors) <= 128 and type(revoked) is list and len(revoked) <= 256,
         "missing authors or invalid revocation list")
    for name in [policy["key_id"], policy["reviewer_id"], policy["latest_review_id"], *authors, *revoked]:
        need(type(name) is str and re.fullmatch("[A-Za-z0-9_.-]{1,120}", name), "invalid principal")
    need(policy["key_revoked"] is False and policy["independence_reviewed"] is True and
         statement["key_id"] == policy["key_id"] and statement["reviewer_id"] == policy["reviewer_id"] and
         policy["reviewer_id"].lower() not in {a.lower() for a in authors} and
         statement["review_id"] == policy["latest_review_id"] and statement["review_id"] not in revoked,
         "review revoked, superseded, unauthorized or not independent")
    for row in (policy, statement):
        need(all(type(row[k]) is int for k in ("issued_at", "expires_at")) and
             0 <= row["issued_at"] <= now < row["expires_at"] <= row["issued_at"] + DAY,
             "stale or future review or policy")
    need(q.digest(statement["scope"]) == q.digest(scope) == policy["scope_sha256"], "reviewed scope changed")
    verify_signature(policy["public_key"], envelope["signature"], statement)


def snapshot(data):
    """Only an independent receiver-owned decision can meet this candidate gate."""
    tuples = [t for t in data["selected_tuples"] if q.TUPLE_CONTRACTS[t][2]]
    if not tuples or data["mode"] != "candidate":
        return {"status": "NOT_APPLICABLE"}
    result = {"status": "BLOCKED", "tuples": tuples}
    if not data["source"]["clean"] or "execution_plan" not in data or sys.platform != "linux":
        return {**result, "reason": "CLEAN_LINUX_OPERATIONAL_PLAN_REQUIRED"}
    try:
        reports = [_read("static.json"), _read("runtime.json")]
        scope = _scope(data, tuples, reports)
        result["scope"] = scope
        raw_policy, policy = _read("policy.json")
        raw_review, envelope = _read("review.json")
        _verify(policy, envelope, scope, int(time.time()))
        need(raw_policy == _read("policy.json")[0] and raw_review == _read("review.json")[0] and
             all(_read(k)[0] == r[0] for k, r in zip(("static.json", "runtime.json"), reports)),
             "backend evidence changed while checking")
        _verify(policy, envelope, scope, int(time.time()))
        return {**result, "status": APPROVED, "policy_sha256": q.digest(raw_policy),
                "review_sha256": q.digest(raw_review), "review_id": policy["latest_review_id"]}
    except FileNotFoundError:
        return {**result, "reason": "BACKEND_EVIDENCE_OR_POLICY_ABSENT"}
    except (OSError, ValueError, KeyError, IndexError, TypeError, AttributeError, RecursionError, AppError):
        return {**result, "reason": "BACKEND_EVIDENCE_OR_POLICY_REJECTED"}


def recheck(data):
    before = data.get("candidate_backend_review")
    after = snapshot(data)
    if after["status"] == APPROVED and q.digest(after) != q.digest(before):
        return {"status": "BLOCKED", "reason": "BACKEND_REVIEW_CHANGED_AFTER_FREEZE"}
    return after
