"""Origin-aware reading of actual source-bound segmented observations.

New observation campaigns and retained interrupted prefixes are different
evidence origins.  This receiver never converts either into an original v2
execution, never derives a PASS from a test start, and never reconstructs a
missing process termination.  A campaign without a full frozen compiler
runtime remains an observation even when every selected method passes.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from copy import deepcopy
from datetime import datetime
import importlib.util
import math
from pathlib import Path
import re
import sys

try:
    from .unified_composite_compiler_evidence_v3 import (
        EvidenceBundle, canonical, digest, need, parse, read_regular, valid)
except ImportError:
    from unified_composite_compiler_evidence_v3 import (
        EvidenceBundle, canonical, digest, need, parse, read_regular, valid)

METHOD = re.compile(r"[A-Za-z_][A-Za-z0-9_.]*\.test_[A-Za-z0-9_]+\Z")
FORMAT = "Permansson.OriginAwareMethodEvidence.v3"
AUDITOR_SHA256 = "925504e679f167e485d1db0651e8c33b6e7774477c3eb3816375f5cd70ed4221"
SUPERVISOR_SHA256 = "b4a83839765751316f2e28a82d7fc9e2a341a789a8f6db1e6a571fd711c34b50"
PREFIX_AUDITOR_SHA256 = "0015b2beb9e8425de722d826b8d579f3155be5857662a255390f39c97afa9e2c"
PYTHON_FIELDS = {"python", "python_binary", "python_sha256", "python_prefix", "python_base_prefix",
                 "python_venv_config_sha256", "python_version"}
EXPECTED_SKIPS = {
    "test_assurance_qualification.AssuranceQualification.test_source_bound_hosted_qualification":
        "requires an actual hosted check",
    "test_native_qualification_receipt.NativeQualificationContextTests.test_ci_qualification":
        "requires a real GitHub event",
}
OUTCOMES = {"PASS", "FAIL", "ERROR", "SKIPPED", "EXPECTED_FAILURE", "UNEXPECTED_SUCCESS"}
DENIALS = {"full_research_qualified": False, "full_source_qualification_complete": False,
           "local_complete": False, "release_complete": False, "qualification_promotion": False,
           "independent_acceptance": False, "production_qualified": False,
           "publication_authorized": False, "release_authorized": False}


def finite(value):
    return type(value) in (float, int) and math.isfinite(value) and value >= 0


def timestamp(value):
    need(type(value) is str, "timestamp must be text")
    result = datetime.fromisoformat(value)
    need(result.tzinfo is not None and result.utcoffset().total_seconds() == 0, "UTC timestamp required")
    return result


def exact_ids(expected, actual):
    need(type(actual) is list and actual and all(valid(i, METHOD) for i in actual)
         and len(actual) == len(set(actual)) and set(actual) == set(expected),
         "method identities are missing, repeated or substituted")


def module_selection(full_methods, selected_methods, selected_modules):
    exact_ids(full_methods, full_methods)
    exact_ids(selected_methods, selected_methods)
    need(type(selected_modules) is list and selected_modules and len(selected_modules) == len(set(selected_modules)),
         "invalid module selection")
    required = {m for m in full_methods if m.split(".")[0] in selected_modules}
    need(set(selected_methods) == required and
         {m.split(".")[0] for m in selected_methods} == set(selected_modules),
         "selection splits a test module or names a foreign module")


def inspect_journal(raw, methods, *, complete, legacy=False):
    """Interpret raw outer worker events, not nested stdout unittest labels."""
    exact_ids(methods, methods)
    need(type(raw) is bytes and len(raw) <= 64_000_000 and (raw or not complete), "invalid bounded journal")
    if not raw:
        return {"starts": {}, "outcomes": {}, "timings": {}, "stop_indexes": {},
                "rows": [], "active_method": None, "tail_excluded": False,
                "errors": [], "legacy_end": False}
    lines = raw.splitlines(keepends=True)
    need(len(lines) <= max(10000, 50 * len(methods)), "journal exceeds event bound")
    tail_excluded = not lines[-1].endswith(b"\n")
    need(not (complete and tail_excluded), "complete journal has an unterminated record")
    if tail_excluded:
        lines.pop()
    rows = [parse(line) for line in lines]
    expected = set(methods)
    starts, stops, timings, indexes, errors = {}, {}, {}, {}, []
    active = None
    begin = end = False
    for index, row in enumerate(rows):
        need(type(row) is dict, "journal event must be an object")
        timestamp(row.get("utc"))
        kind = row.get("event")
        need(not end, "journal event follows terminal SEGMENT_END")
        if legacy and kind == "SEGMENT_BEGIN":
            need(index == 0 and not begin and type(row.get("method_count")) is int
                 and row["method_count"] == len(methods), "legacy segment begin differs")
            begin = True
            continue
        if legacy and kind == "SEGMENT_END":
            need(active is None and type(row.get("complete")) is bool,
                 "legacy terminal event is incomplete")
            end = True
            continue
        if legacy and kind == "ERROR":
            need(type(row.get("method")) is str, "invalid legacy error identity")
            errors.append(row)
            continue
        need(kind in ("START", "STOP") and set(row) ==
             ({"event", "utc", "method"} if kind == "START" else
              {"event", "utc", "method", "outcome", "elapsed_seconds"}),
             "unknown journal event or fields")
        method = row["method"]
        need(type(method) is str and method in expected, "foreign journal method")
        if kind == "START":
            need(active is None and method not in starts, "duplicate or overlapping method start")
            starts[method] = index
            active = method
        else:
            need(active == method and method not in stops, "method stop lacks its matching start")
            need(row["outcome"] is None or type(row["outcome"]) is str and row["outcome"] in OUTCOMES,
                 "unrecognized literal outcome")
            need(finite(row["elapsed_seconds"]), "invalid method duration")
            stops[method] = row["outcome"]
            timings[method] = row["elapsed_seconds"]
            indexes[method] = index
            active = None
    if complete:
        need(active is None and set(starts) == set(stops) == expected, "incomplete method execution journal")
    blocks = []
    for method in starts:
        module = method.split(".")[0]
        if not blocks or blocks[-1] != module:
            blocks.append(module)
    need(len(blocks) == len(set(blocks)), "module reentry breaks fixture boundary")
    return {"starts": starts, "outcomes": stops, "timings": timings, "stop_indexes": indexes,
            "rows": rows, "active_method": active, "tail_excluded": tail_excluded,
            "errors": errors, "legacy_end": end}


def observed_command_view(receipt, runtime, argv, cwd, first_method_start):
    """Versioned repair for a retained, observed exec/cmdline sampling race.

    The only permitted gap is an initially empty argv.  Actual timestamped
    metadata for the SAME pidfd-owned process must show the expected command
    before the first outer test starts.  Requested fields never fill a gap.
    Raw receipts remain unchanged; callers record this projection separately.
    """
    command = receipt["command_process"]
    need(command.get("argv") == [], "not the narrowly supported initial argv gap")
    identity = {k: command[k] for k in ("pid", "start_ticks", "pid_namespace")}
    rows = [r for r in receipt["tracked_processes"] if r.get("identity") == identity]
    need(len(rows) == 1, "raw command identity is absent or ambiguous")
    row = rows[0]
    need(row["initial"] == command and row.get("ownership") == "DIRECT_POPEN_CHILD"
         and row.get("label") == "COMMAND" and row.get("pidfd_opened") is True
         and row.get("exited") is True and row.get("pidfd_closed_after_exit") is True
         and type(row.get("reaped_returncode")) is int, "raw command lacks pidfd terminal ownership")
    supervisor = receipt["supervisor_process"]
    need(identity["pid_namespace"] == supervisor["pid_namespace"]
         and command["ppid"] == supervisor["pid"]
         and command["session"] == command["process_group"] == command["pid"]
         and command["exe"] == runtime["python_binary"] and command["cwd"] == cwd,
         "initial metadata has a gap beyond argv")
    observations = row.get("observations")
    need(type(observations) is list and len(observations) >= 2
         and type(row.get("metadata_observations_total")) is int
         and row["metadata_observations_total"] == len(observations), "metadata history truncated")
    start, finish, first_test = (timestamp(v) for v in
        (receipt["started_utc"], receipt["completed_utc"], first_method_start))
    need(start <= first_test <= finish, "first method timestamp outside supervised interval")
    selected, selected_index, prior = None, None, start
    for index, observed in enumerate(observations):
        at = timestamp(observed["utc"])
        need(prior <= at <= finish, "metadata timestamps are unordered or outside execution")
        prior = at
        need(all(observed.get(k) == v for k, v in identity.items())
             and observed.get("ppid") == command["ppid"]
             and observed.get("session") == command["session"]
             and observed.get("process_group") == command["process_group"],
             "metadata has PID reuse, namespace or ownership discontinuity")
        live = observed.get("state") not in {"Z", "X", "x"}
        need(observed.get("exe") in (runtime["python_binary"], None)
             and observed.get("cwd") in (cwd, None)
             and (not live or observed.get("exe") == runtime["python_binary"] and observed.get("cwd") == cwd),
             "metadata has foreign executable or directory")
        actual = observed.get("argv")
        need(type(actual) is list and (not actual or actual == argv), "metadata has contradictory actual argv")
        if actual and live and selected is None:
            need(at < first_test, "actual command was first observed after test execution began")
            selected = {k: v for k, v in observed.items() if k != "utc"}
            selected_index = index
        elif selected is not None and live:
            need(actual == argv, "later live metadata loses actual command identity")
    need(selected is not None, "no actual nonempty argv before test execution")
    projected = deepcopy(receipt)
    projected["command_process"] = selected
    projected["tracked_processes"][receipt["tracked_processes"].index(row)]["initial"] = selected
    return projected, {"format": "Permansson.ObservedCommandMetadataProjection.v3",
        "rule": "SAME_PIDFD_IDENTITY_ACTUAL_COMMAND_OBSERVED_BEFORE_FIRST_METHOD",
        "identity": identity, "selected_observation_index": selected_index,
        "selected_observation_utc": observations[selected_index]["utc"],
        "first_method_start_utc": first_method_start,
        "raw_receipt_sha256": digest(canonical(receipt)),
        "derived_view_sha256": digest(canonical(projected)),
        "raw_receipt_modified": False, "requested_argv_substituted": False}


class CleanupVerifier:
    """Reuse the preserved raw pidfd/ancestry/exits validators unchanged.

    Only original-to-retained filesystem locations and the explicitly pinned
    reset-v3 supervisor identity are bound here.  No validation predicate or
    source file is modified.  All paths come from receiver-selected bindings.
    """

    def __init__(self, bundle, binding, auditor_path, supervisor_path):
        self.bundle, self.binding = bundle, binding
        auditor_path, supervisor_path = Path(auditor_path), Path(supervisor_path)
        need(digest(read_regular(auditor_path)) == AUDITOR_SHA256, "preserved cleanup auditor differs")
        self.supervisor_bytes = read_regular(supervisor_path)
        need(digest(self.supervisor_bytes) == SUPERVISOR_SHA256, "preserved reset supervisor differs")
        required = {"origin_output", "origin_repo", "harness_path", "supervisor_path", "wrapper_argv"}
        need(type(binding) is dict and set(binding) == required, "invalid receiver cleanup locations")
        need(all(type(binding[k]) is str and Path(binding[k]).is_absolute() for k in required - {"wrapper_argv"}),
             "absolute origin locations required")
        need(type(binding["wrapper_argv"]) is list and len(binding["wrapper_argv"]) >= 3,
             "explicit original wrapper command required")
        spec = importlib.util.spec_from_file_location("_pinned_raw_cleanup_auditor", auditor_path)
        audit = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(audit)
        audit.REPO = Path(binding["origin_repo"])
        audit.WORK = Path(binding["origin_output"]).parent
        audit.SUPERVISION = Path(binding["supervisor_path"])
        audit.SUPERVISION_SHA = SUPERVISOR_SHA256
        self.audit = audit

    def raw(self, path):
        path = Path(path)
        if path == self.audit.SUPERVISION:
            return self.supervisor_bytes
        relative = path.relative_to(Path(self.binding["origin_output"]))
        return self.bundle.read(relative.as_posix())

    def read(self, path):
        return parse(self.raw(path))

    def hash(self, path):
        return digest(self.raw(path))

    def calibration(self, runtime):
        return self.audit._check_calibration(
            Path(self.binding["origin_output"]) / "calibration.json", runtime,
            self.binding["wrapper_argv"], self)

    def cleanup(self, sid, invocation, runtime, environment, timeout, calibration):
        output = Path(self.binding["origin_output"])
        argv = [runtime["python"], "-B", self.binding["harness_path"], "worker",
                "--output", str(output), "--segment", sid]
        path = output / sid / "cleanup.json"
        def verify(inputs):
            return self.audit._check_cleanup(path, invocation, runtime,
                environment, self.binding["wrapper_argv"], argv, output / sid / "run.log",
                timeout, calibration, inputs)
        try:
            result = verify(self)
            result["metadata_validation"] = "UNCHANGED_RAW_RECEIPT_PREDICATES"
            return result
        except self.audit.AuditError as original_error:
            raw = self.read(path)
            need(str(original_error) == "phase command: actual process metadata/runtime differs"
                 and raw.get("command_process", {}).get("argv") == [],
                 "raw cleanup validation failed: " + str(original_error))
            # Validate unmodified ownership, census and all terminal records first.
            self.audit._receipt_inventory(raw, raw["supervisor_process"], "raw metadata projection")
            self.audit._positive_child_inventory(raw, raw["supervisor_process"], raw["command_process"],
                                                "raw command", "DIRECT_COMMAND_CAPABILITY_CHECK")
            first = parse(self.raw(output / sid / "events.jsonl").splitlines()[0])
            need(first.get("event") == "START", "first actual test start is absent")
            view, projection = observed_command_view(raw, runtime, argv, str(self.audit.REPO), first["utc"])
            projection["raw_file_sha256"] = self.hash(path)
            projection["original_strict_validation_failure"] = str(original_error)
            outer = self
            class DerivedInputs:
                def read(self, value):
                    return view if Path(value) == path else outer.read(value)
                def hash(self, value):
                    return outer.hash(value)
            result = verify(DerivedInputs())
            result["metadata_validation"] = "EXPLICIT_SAME_IDENTITY_OBSERVATION_PROJECTION_V3"
            result["metadata_projection"] = projection
            return result


def offline_provisioning(bundle, plan, binding, origin_output):
    """Verify the explicit offline pip extension independently of frozen q runtime.

    The reviewed producer checks the actual configuration and every wheel at
    each binding boundary.  This receiver validates their pinned snapshots;
    it never treats a pip dry-run as an executed test or a package approval.
    """
    policy = plan.get("offline_provisioning")
    need(binding.get("offline_provisioning") == policy, "offline provisioning binding differs")
    if policy is None:
        return None
    need(type(policy) is dict and set(policy) == {
        "format", "config_path", "config_sha256", "wheelhouse_path", "wheelhouse_manifest_sha256"}
        and policy["format"] == "Permansson.OfflinePipProvisioning.v1"
        and valid(policy["config_sha256"]) and valid(policy["wheelhouse_manifest_sha256"]),
        "invalid versioned offline provisioning policy")
    need(policy["config_path"] == str(Path(origin_output) / "provisioning/pip.conf"),
         "offline configuration must be the task-owned campaign snapshot")
    wheelhouse = policy["wheelhouse_path"]
    need(type(wheelhouse) is str and re.fullmatch(r"/[A-Za-z0-9_./-]+", wheelhouse)
         and Path(wheelhouse).as_posix() == wheelhouse
         and all(part not in ("", ".", "..") for part in wheelhouse[1:].split("/")),
         "offline wheelhouse must be a canonical absolute directory")
    expected = ("[global]\nno-index = true\nfind-links = " + wheelhouse + "\n").encode()
    need(bundle.read("provisioning/pip.conf", policy["config_sha256"]) == expected,
         "offline pip configuration contains unreviewed options or links")
    manifest = bundle.json("provisioning/wheelhouse_manifest.json", policy["wheelhouse_manifest_sha256"])
    need(type(manifest) is dict and set(manifest) == {"format", "files"}
         and manifest["format"] == "Permansson.OfflineWheelhouseManifest.v1"
         and type(manifest["files"]) is dict and 0 < len(manifest["files"]) <= 4096,
         "invalid complete offline wheelhouse manifest")
    for name, row in manifest["files"].items():
        need(type(name) is str and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.+-]*\.whl", name)
             and type(row) is dict and set(row) == {"sha256", "bytes"}
             and valid(row["sha256"]) and type(row["bytes"]) is int
             and 0 < row["bytes"] <= 128_000_000, "invalid offline wheel identity")
    return policy


def _verify_campaign(bundle, original_freeze, original_freeze_sha256,
                     receiver_locations, auditor_path, supervisor_path,
                     harness_path, harness_sha256, q=None, *, frozen_runtime=False, terminal_prefix=False):
    """Re-derive a whole-module campaign from sealed raw evidence.

    Missing/foreign/tampered evidence fails closed.  Successful source-bound
    methods retain their actual Python identity and lack of compiler binding.
    """
    if q is None:
        from verification.research import unified_integration_qualification as q
    source = original_freeze["source"]
    q.verify_freeze(original_freeze, check_source=False)
    policy_raw = (q.AREA / "qualification_scope.v2.json").read_bytes()
    policy = parse(policy_raw)
    need(original_freeze["scope_sha256"] == digest(policy_raw)
         and original_freeze["test_methods"] == policy["test_methods"], "original frozen policy differs")
    q.clean_source(q.ROOT, source["commit"], source["tree"])
    source_files = q.source_inventory(q.ROOT, source["commit"])
    need(source_files == original_freeze["sources"], "actual source differs from original freeze")
    plan = bundle.json("plan.json")
    area = plan.get("area") if frozen_runtime else "research"
    need(area in ("research", "application"), "unknown frozen test area")
    plan_format = "Permansson.FrozenSegmentPlan.v3" if frozen_runtime else "Permansson.SourceBoundSegmentPlan.v1"
    need(plan.get("format") == plan_format
         and plan.get("origin_freeze_sha256") == original_freeze_sha256
         and plan.get("qualification_promotion") is False
         and plan.get("original_v2_verdict_preserved") is True
         and plan.get("authority") == q.AUTHORITY
         and plan.get("execution") == "SEQUENTIAL_FRESH_PROCESSES_WHOLE_MODULES",
         "wrong source-bound plan or authority")
    binding = plan["binding"]
    need(valid(harness_sha256) and digest(read_regular(harness_path)) == harness_sha256
         and binding.get("observation_harness_sha256") == harness_sha256,
         "observation harness differs from receiver-reviewed source")
    need(binding.get("source") == source and binding.get("sources_sha256") == digest(q.canonical(source_files))
         and binding.get("original_runner_sha256") == q.digest(Path(q.__file__))
         and binding.get("supervisor_sha256") == SUPERVISOR_SHA256
         and binding.get("compiler_observation_performed") is False
         and binding.get("full_v2_runtime_verified") is frozen_runtime, "source/runtime binding differs")
    if frozen_runtime:
        need(bundle.json("freeze.json", original_freeze_sha256) == original_freeze
             and binding.get("full_runtime") == original_freeze["runtime"]
             and binding.get("full_runtime_sha256") == digest(q.canonical(original_freeze["runtime"]))
             and binding.get("compiled_closure_sha256") == original_freeze["compiled_closure_sha256"]
             and binding.get("scope_sha256") == original_freeze["scope_sha256"],
             "full frozen runtime, closure or compiler scope differs")
        need(plan.get("carried_pass_methods") == [] and plan.get("carried_pass_modules") == []
             and plan.get("expected_local_skips") == {m: EXPECTED_SKIPS[m] for m in plan["selected_methods"]
                 if area == "research" and m in EXPECTED_SKIPS},
             "full-runtime campaign carries old observations or alters the local skip policy")
    runtime = binding["python_identity"]
    need(type(runtime) is dict and set(runtime) == PYTHON_FIELDS
         and valid(runtime["python_sha256"]) and type(runtime["python_version"]) is str
         and all(type(runtime[k]) is str and Path(runtime[k]).is_absolute() for k in
                 ("python", "python_binary", "python_prefix", "python_base_prefix"))
         and (runtime["python_venv_config_sha256"] is None or valid(runtime["python_venv_config_sha256"])),
         "incomplete actual Python identity")
    full_methods = plan["full_area_methods" if frozen_runtime else "full_research_methods"]
    exact_ids(policy["test_methods"][area], full_methods)
    module_selection(full_methods, plan["selected_methods"], plan["selected_modules"])
    need(plan["not_selected_methods"] == sorted(set(full_methods) - set(plan["selected_methods"])),
         "unselected inventory differs")
    segments = plan["segments"]
    need(type(segments) is list and segments and len({s["id"] for s in segments}) == len(segments),
         "empty or duplicate segments")
    assigned = []
    for segment in segments:
        need(set(segment) == {"id", "modules", "methods", "timeout_seconds"}
             and re.fullmatch(r"P[0-9]{3,}", segment["id"])
             and type(segment["timeout_seconds"]) is int and segment["timeout_seconds"] == 7200,
             "unrecognized segment identity or budget")
        module_selection(full_methods, segment["methods"], segment["modules"])
        assigned.extend(segment["methods"])
    exact_ids(plan["selected_methods"], assigned)
    environment = {"PATH": str(Path(runtime["python"]).parent) + ":/usr/bin:/bin",
        "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "LEAN_NUM_THREADS": "1",
        "PYTHONDONTWRITEBYTECODE": "1", "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1",
        "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null",
        "TMPDIR": str(Path(receiver_locations["origin_output"]) / "temporary")}
    provisioning = None
    if frozen_runtime:
        extension = {"TMPDIR": str(Path(receiver_locations["origin_output"]) / "temporary")}
        provisioning = offline_provisioning(bundle, plan, binding, receiver_locations["origin_output"])
        if provisioning is not None:
            extension["PIP_CONFIG_FILE"] = provisioning["config_path"]
        need(plan.get("environment_extension") == extension, "unreviewed full-runtime environment extension")
        environment = {**q.runtime_environment(original_freeze["runtime"]), **extension}
        need(plan.get("environment_base") == q.runtime_environment(original_freeze["runtime"]),
             "base frozen environment differs")
        need(runtime == {k: original_freeze["runtime"][k] for k in PYTHON_FIELDS},
             "actual Python identity differs from full frozen runtime")
    need(plan["environment"] == environment, "unreviewed environment or hosted-context injection")
    cleanup = CleanupVerifier(bundle, receiver_locations, auditor_path, supervisor_path)
    calibration = cleanup.calibration(runtime)
    if frozen_runtime:
        launch = bundle.json("launch.json")
        need(launch.get("format") == "Permansson.FrozenSegmentLaunch.v3"
             and launch.get("wrapper_argv") == receiver_locations["wrapper_argv"]
             and launch.get("cwd") == calibration["supervisor_process"]["cwd"]
             and launch.get("plan_sha256") == digest(bundle.read("plan.json"))
             and launch.get("origin_freeze_sha256") == original_freeze_sha256
             and launch.get("binding") == binding and launch.get("worker_environment") == environment,
             "frozen controller launch differs from actual calibrated process")
    if terminal_prefix:
        need(frozen_runtime, "only the new frozen protocol supports terminal-prefix diagnostics")
        observation = bundle.json("progress.json")
        need(observation.get("format") == "Permansson.FrozenSegmentProgress.v3"
             and observation.get("terminal_campaign") is False
             and observation.get("qualification_promotion") is False
             and observation.get("plan_sha256") == digest(bundle.read("plan.json"))
             and observation.get("origin_freeze_sha256") == original_freeze_sha256,
             "invalid actual controller progress snapshot")
    else:
        observation = bundle.json("observation.json")
        observation_format = "Permansson.FrozenSegmentsObservation.v3" if frozen_runtime else "Permansson.SourceBoundSegmentsObservation.v1"
        need(observation.get("format") == observation_format
             and observation.get("plan_sha256") == digest(bundle.read("plan.json"))
             and observation.get("origin_freeze_sha256") == original_freeze_sha256
             and observation.get("binding") == binding and observation.get("authority") == q.AUTHORITY
             and all(observation.get(k) is False for k in ("full_research_qualified", "local_complete", "release_complete"))
             and observation.get("original_v2_verdict_preserved") is True, "invalid campaign observation")
        if frozen_runtime:
            need(observation.get("area") == area and observation.get("full_v2_runtime_verified") is True,
                 "frozen observation area/runtime contract differs")
        need(bundle.json("postcheck.json", observation["postcheck_sha256"]) == binding
             and observation["source_runtime_unchanged"] is True, "campaign postcheck differs")
    refs = observation["invocations"]
    need(type(refs) is list and [r["id"] for r in refs] == [s["id"] for s in segments[:len(refs)]],
         "terminal invocation list is not an exact plan prefix")
    supported, outcomes, history, skipped, segment_results = {}, {}, {}, {}, []
    for segment, ref in zip(segments, refs, strict=False):
        sid = segment["id"]
        invocation = bundle.json(sid + "/invocation.json", ref["invocation_sha256"])
        bundle.read(sid + "/run.log", ref["log_sha256"])
        bundle.read(sid + "/cleanup.json", ref["cleanup_sha256"])
        terminal = cleanup.cleanup(sid, invocation, runtime, environment, segment["timeout_seconds"], calibration)
        need(ref["exit_code"] == invocation["exit_code"] and ref["cleanup_verified"] is True
             and ref["timed_out"] is terminal["command_result"]["timed_out"]
             and ref["command_status"] == terminal["command_result"]["status"]
             and type(ref["actual_process_returncode"]) is int
             and ref["actual_process_returncode"] == terminal["command_result"]["actual_process_returncode"],
             "campaign invocation summary differs")
        if "worker_sha256" not in ref:
            if frozen_runtime:
                need(bundle.json(sid + "/controller.postcheck.json", ref["controller_postcheck_sha256"]) == binding,
                     "incomplete worker lacks controller full-runtime check before continuation")
            segment_results.append({"segment_id": sid, "status": "TERMINAL_WITHOUT_COMPLETE_WORKER",
                                    "terminal": terminal, "selected_methods": segment["methods"]})
            history[sid] = {"status": "TERMINAL_WITHOUT_COMPLETE_WORKER",
                "literal_process_result": terminal["command_result"],
                "raw_partial_artifacts": {name: row["sha256"] for name, row in bundle.files.items()
                    if name.startswith(sid + "/")}, "accepted_methods": []}
            continue
        worker = bundle.json(sid + "/worker.json", ref["worker_sha256"])
        worker_format = "Permansson.FrozenSegmentWorker.v3" if frozen_runtime else "Permansson.SourceBoundSegmentWorker.v1"
        need(worker.get("format") == worker_format
             and worker.get("segment_id") == sid and worker.get("origin_freeze_sha256") == original_freeze_sha256
             and worker.get("plan_sha256") == digest(bundle.read("plan.json"))
             and worker.get("full_v2_runtime_verified") is frozen_runtime and worker.get("authority") == q.AUTHORITY,
             "foreign segment worker or upgraded authority")
        if frozen_runtime:
            need(worker.get("area") == area and worker.get("compiler_observation_performed") is False
                 and worker.get("qualification_promotion") is False, "frozen worker area or authority differs")
            need(bundle.json(sid + "/discovery.json", worker["discovery_sha256"]) ==
                 {"area": area, "methods": full_methods}, "actual full area discovery differs")
        record = bundle.json(sid + "/methods.json", worker["methods_sha256"])
        need(set(record) == {"format", "discovered", "outcomes", "errors"}
             and record["format"] == "Permansson.UnifiedTestMethods.v2"
             and type(record["outcomes"]) is dict and type(record["errors"]) is list,
             "invalid literal method record")
        exact_ids(segment["methods"], record["discovered"])
        journal = inspect_journal(bundle.read(sid + "/events.jsonl", worker["events_sha256"]),
                                  segment["methods"], complete=worker["complete"] is True)
        ordinary = {m: v for m, v in record["outcomes"].items() if m in segment["methods"]}
        need(ordinary == journal["outcomes"]
             and all(type(v) is str and v in OUTCOMES for v in record["outcomes"].values()),
             "literal outcomes disagree with raw events")
        for extra in set(record["outcomes"]) - set(ordinary):
            owner = cleanup.audit._owner(extra, set(segment["methods"]))
            need(owner and owner["kind"] != "METHOD", "unmapped fixture or subtest outcome")
        for error in record["errors"]:
            need(type(error) is dict and set(error) == {"method", "traceback"}
                 and type(error["traceback"]) is str and error["traceback"]
                 and cleanup.audit._owner(error["method"], set(segment["methods"])),
                 "unmapped execution error")
        need(bundle.json(sid + "/precheck.json", worker["precheck_sha256"]) == binding
             and bundle.json(sid + "/postcheck.json", worker["postcheck_sha256"]) == binding
             and worker["source_runtime_unchanged"] is True, "segment source/runtime changed")
        complete = set(record["outcomes"]) == set(segment["methods"]) == set(journal["timings"])
        passed = complete and not record["errors"] and all(v == "PASS" for v in ordinary.values())
        need(worker["complete"] is complete and worker["all_selected_methods_passed"] is passed
             and worker["counts"] == dict(Counter(record["outcomes"].values()))
             and worker["timings_seconds"] == journal["timings"]
             and finite(worker["duration_seconds"]) and worker["duration_seconds"] <= invocation["wall_seconds"] + 1,
             "worker completion/count/timing differs from raw evidence")
        need(type(worker["skips"]) is dict
             and set(worker["skips"]) == {m for m, v in record["outcomes"].items() if v == "SKIPPED"}
             and all(type(reason) is str for reason in worker["skips"].values()), "skip reasons differ")
        locally_expected = complete and not record["errors"] and all(
            outcome == ("SKIPPED" if area == "research" and name in EXPECTED_SKIPS else "PASS")
            and (outcome != "SKIPPED" or worker["skips"].get(name) == EXPECTED_SKIPS[name])
            for name, outcome in ordinary.items())
        if frozen_runtime:
            need(worker.get("locally_expected_outcomes") is locally_expected
                 and worker.get("expected_outcomes") == {m: "SKIPPED" if area == "research" and m in EXPECTED_SKIPS
                                                        else "PASS" for m in segment["methods"]},
                 "frozen worker expected-outcome summary differs")
        accepted = locally_expected if frozen_runtime else passed
        need(invocation["exit_code"] == (0 if accepted else 1)
             and type(invocation["exit_code"]) is int, "worker and process terminal outcomes differ")
        need(not (set(outcomes) & set(record["outcomes"])), "duplicate campaign observation")
        outcomes.update(record["outcomes"])
        skipped.update(worker["skips"])
        history[sid] = {"outcomes": record["outcomes"], "errors": record["errors"],
                        "literal_process_result": terminal["command_result"]}
        good_boundary = (complete and not record["errors"] and accepted
                         and terminal["command_result"]["timed_out"] is False
                         and terminal["command_result"]["actual_process_returncode"] == 0)
        for method, outcome in ordinary.items():
            supported[method] = {"local_outcome": outcome, "skip_reason": worker["skips"].get(method),
                "origin": "FROZEN_RUNTIME_SEGMENT_OBSERVATION" if frozen_runtime else "SOURCE_BOUND_SEGMENT_OBSERVATION",
                "area": area, "segment_id": sid,
                "method_observation_supported": good_boundary,
                "required_origin": "HOSTED_RESEARCH_JOB" if method in EXPECTED_SKIPS else "LOCAL_REPLAY",
                "runtime_sha256": digest(q.canonical(original_freeze["runtime"] if frozen_runtime else runtime)),
                "offline_provisioning_sha256": digest(canonical(provisioning)) if provisioning else None,
                "origin_freeze_sha256": original_freeze_sha256,
                "complete_v2_runtime_bound": frozen_runtime, "terminal_execution_supported": good_boundary,
                "worker_sha256": ref["worker_sha256"], "terminal_cleanup_sha256": ref["cleanup_sha256"]}
        segment_results.append({"segment_id": sid, "complete": complete,
            "all_selected_methods_passed": passed, "terminal": terminal,
            "counts": worker["counts"], "errors": record["errors"]})
    if terminal_prefix:
        need(observation["observed_counts"] == dict(Counter(outcomes.values())),
             "controller prefix counts differ from actual segment records")
    else:
        need(observation["observed_outcomes"] == outcomes and observation["counts"] == dict(Counter(outcomes.values())),
             "aggregate outcomes differ from actual segment records")
    actual_passes = sorted(m for m, row in supported.items() if row["method_observation_supported"] and row["local_outcome"] == "PASS")
    pass_key = "validated_local_pass_methods" if frozen_runtime else "validated_source_bound_pass_methods"
    if not terminal_prefix:
        need(observation[pass_key] == actual_passes,
             "aggregate PASS list was not derived from supported complete segments")
    if frozen_runtime and not terminal_prefix:
        need(observation["validated_local_observed_methods"] == sorted(m for m, r in supported.items()
             if r["method_observation_supported"])
             and observation.get("all_selected_local_methods_observed") is
                 (set(observation["validated_local_observed_methods"]) == set(plan["selected_methods"])),
             "aggregate frozen observation list differs")
    missing = sorted(set(plan["selected_methods"]) - set(outcomes))
    if not terminal_prefix:
        need(observation["missing_selected_methods"] == missing
             and observation["not_selected_methods"] == plan["not_selected_methods"], "aggregate missing scope differs")
    unobserved_segments = []
    for segment in segments[len(refs):]:
        sid = segment["id"]
        retained = {name: digest(bundle.read(name)) for name in sorted(bundle.files)
                    if name.startswith(sid + "/")}
        status = "NO_TERMINAL_INVOCATION_IN_SELECTED_CAPTURE"
        item = {"id": sid, "modules": segment["modules"], "methods": segment["methods"],
                "status": status, "raw_partial_artifacts": retained}
        unobserved_segments.append(item)
        if retained:
            history[sid] = {"status": status, "raw_partial_artifacts": retained,
                            "accepted_methods": [], "completion_inferred_from_artifact_names": False}
    q.clean_source(q.ROOT, source["commit"], source["tree"])
    return {"format": FORMAT, "status": "FROZEN_RUNTIME_TERMINAL_PREFIX_RECONCILED" if terminal_prefix else
            "FROZEN_RUNTIME_SEGMENT_OBSERVATIONS_RECONCILED" if frozen_runtime
            else "SOURCE_BOUND_SEGMENT_OBSERVATIONS_RECONCILED", "area": area,
        "source": source, "origin_freeze_sha256": original_freeze_sha256,
        "evidence_manifest_sha256": bundle.manifest_sha256,
        "actual_runtime": original_freeze["runtime"] if frozen_runtime else runtime,
        "actual_runtime_sha256": digest(q.canonical(original_freeze["runtime"] if frozen_runtime else runtime)),
        "offline_provisioning": provisioning,
        "method_evidence": supported, "literal_outcomes": outcomes, "skip_reasons": skipped,
        "supported_pass_methods": actual_passes, "segments": segment_results, "attempt_history": history,
        "source_bound_selected_methods": plan["selected_methods"],
        "missing_selected_methods": missing, "terminal_campaign_observed": not terminal_prefix,
        "producer_progress_record_preserved": terminal_prefix,
        "origin_completion_unit": "WHOLE_MODULES_IN_TERMINAL_WORKER_SEGMENT",
        "unobserved_planned_segments": unobserved_segments,
        "not_selected_methods": plan["not_selected_methods"],
        "verified_input_sha256": dict(bundle.read_pins),
        "original_v2_verdict_preserved": True,
        "complete_v2_runtime_bound": frozen_runtime, "compiler_evidence": "SEPARATE_MATCHING_FROZEN_COMPILER_RECEIPT_REQUIRED",
        "local_provenance": "RECEIVER_PINNED_DETACHED_BYTES_NOT_HOSTED_ATTESTATION", **DENIALS}


def verify_sourcebound_campaign(bundle, original_freeze, original_freeze_sha256,
                                receiver_locations, auditor_path, supervisor_path,
                                harness_path, harness_sha256, q=None):
    return _verify_campaign(bundle, original_freeze, original_freeze_sha256,
        receiver_locations, auditor_path, supervisor_path, harness_path, harness_sha256, q,
        frozen_runtime=False)


def verify_frozen_campaign(bundle, frozen, freeze_sha256, receiver_locations,
                           auditor_path, supervisor_path, harness_path, harness_sha256, q=None):
    return _verify_campaign(bundle, frozen, freeze_sha256,
        receiver_locations, auditor_path, supervisor_path, harness_path, harness_sha256, q,
        frozen_runtime=True)


def verify_frozen_terminal_prefix(bundle, frozen, freeze_sha256, receiver_locations,
                                  auditor_path, supervisor_path, harness_path, harness_sha256, q=None):
    """Audit sealed copies of real completed batches while a campaign continues.

    Consume actual progress.json, never construct a fictional terminal report.
    Each completed worker can be selected as its own full-runtime origin in
    observe().  Missing workers and an unfinished campaign remain explicit;
    no campaign-complete claim or missing method result is inferred.
    """
    return _verify_campaign(bundle, frozen, freeze_sha256, receiver_locations, auditor_path,
        supervisor_path, harness_path, harness_sha256, q, frozen_runtime=True, terminal_prefix=True)


def verify_inherited_prefix_archives(checkpoint_path, evidence_path, auditor_path, frozen, q=None):
    """Re-derive retained complete-module prefixes with the pinned old auditor.

    Its exact raw ZIP pins, legacy START/STOP/checkpoint rule, and failure
    preservation are unchanged.  Missing original process cleanup is never
    reconstructed, so these rows cannot discharge the full composite gate.
    """
    if q is None:
        from verification.research import unified_integration_qualification as q
    need(sys.flags.optimize == 0, "legacy audit requires enabled assertions")
    need(digest(read_regular(auditor_path)) == PREFIX_AUDITOR_SHA256,
         "preserved prefix auditor source differs")
    spec = importlib.util.spec_from_file_location("_pinned_prefix_archive_auditor", auditor_path)
    audit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit)
    original_pins = {path.name: pin for path, pin in audit.EXPECTED_ZIPS.items()}
    audit.CHECKPOINT, audit.EVIDENCE = Path(checkpoint_path), Path(evidence_path)
    need(audit.CHECKPOINT.name in original_pins and audit.EVIDENCE.name in original_pins,
         "unknown preserved archive identities")
    audit.EXPECTED_ZIPS = {p: original_pins[p.name] for p in (audit.CHECKPOINT, audit.EVIDENCE)}
    q.clean_source(q.ROOT, frozen["source"]["commit"], frozen["source"]["tree"])
    need(q.source_inventory(q.ROOT, frozen["source"]["commit"]) == frozen["sources"],
         "inherited origin source differs")
    assessment, proposal = audit.audit_saved()
    need(assessment["source"] == frozen["source"] and audit.SOURCE == frozen["source"],
         "inherited observations concern another source")
    supported = {}
    for row in assessment["candidate_reusable_pass_modules"]:
        module_selection(frozen["test_methods"]["research"], row["methods"], [row["module"]])
        for name in row["methods"]:
            need(name not in supported and row["recorded_outcomes"][name] == "PASS",
                 "duplicate or non-PASS inherited method")
            supported[name] = {"local_outcome": "PASS", "skip_reason": None,
                "origin": "INHERITED_COMPLETE_MODULE_PREFIX", "area": "research",
                "method_observation_supported": True, "complete_v2_runtime_bound": False,
                "terminal_execution_supported": False,
                "origin_freeze_sha256": "db9067350e77ad5c552faaa74a0ecfa301bb5608d297e6f34b3dbe5b9f5cd151",
                "runtime_sha256": digest(q.canonical(frozen["runtime"])),
                "source_segment": row["source_segment"], "saved_attempt": row["saved_attempt"],
                "fixture_boundary_rule": row["criterion"],
                "boundary_event_index": row["boundary_event_index"],
                "checkpoint_event_index": row["checkpoint_event_index"]}
    return {"format": FORMAT, "status": "INHERITED_MODULE_PREFIX_OBSERVATIONS_RECONCILED",
        "area": "research", "source": frozen["source"], "method_evidence": supported,
        "attempt_history": assessment, "prefix_auditor_sha256": PREFIX_AUDITOR_SHA256,
        "process_cleanup": "NOT_PROVED_FOR_ORIGINAL_PRIMARY_NESTED_SESSIONS",
        "supported_pass_methods": sorted(supported), "complete_v2_runtime_bound": False,
        "original_v2_verdict_preserved": True, **DENIALS}


def verify_retained_application(bundle, frozen, freeze_sha256, receiver_locations,
                                 auditor_path, supervisor_path, q=None):
    """Consume actual original application-v4 records and raw owned exits.

    The unchanged original q.observed_methods predicate is required.  The old
    process, interpreter and freeze identities remain historical identities;
    neither today's runtime nor a newly frozen research origin replaces them.
    """
    if q is None:
        from verification.research import unified_integration_qualification as q
    q.verify_freeze(frozen, check_source=False)
    source = frozen["source"]
    q.clean_source(q.ROOT, source["commit"], source["tree"])
    need(q.source_inventory(q.ROOT, source["commit"]) == frozen["sources"], "application origin source differs")
    launch, result = bundle.json("launch.json"), bundle.json("result.json")
    launcher_pin = "6fe88a7a60228dccd639a9fcf47351d25bd6b54cc2342c64b88a0a99900f6a10"
    need(digest(bundle.read("producer.py")) == launcher_pin and launch.get("launcher_sha256") == launcher_pin,
         "retained application launcher differs")
    need(launch.get("format") == "Permansson.ResetAuxiliaryPhaseLaunch.v1"
         and result.get("format") == "Permansson.ResetAuxiliaryPhaseResult.v1"
         and all(r.get("phase") == "application" and r.get("source") == source
                 and r.get("freeze_sha256") == freeze_sha256
                 and r.get("authority") == q.AUTHORITY and r.get("qualification_promotion") is False
                 for r in (launch, result)), "retained application source, phase or authority differs")
    need(result.get("launch_sha256") == digest(bundle.read("launch.json"))
         and result.get("source_and_runtime_after_verified") is True
         and result.get("method_record_validated") is True
         and result.get("phase_observations_passed") is True,
         "application lacks actual complete post-runtime/source validation")
    runtime = frozen["runtime"]
    output = Path(receiver_locations["origin_output"])
    argv = [runtime["python"], "-B", "-m", "verification.research.unified_integration_qualification",
            "_suite", "--execute", "--area", "application", "--output", str(output / "application.execution.json")]
    environment = q.runtime_environment(runtime)
    need(launch.get("argv") == argv and launch.get("environment") == environment
         and type(launch.get("timeout_seconds")) is int and launch["timeout_seconds"] == 7200,
         "original application command or frozen environment differs")
    checker = CleanupVerifier(bundle, receiver_locations, auditor_path, supervisor_path)
    calibration = checker.calibration(runtime)
    terminal = checker.audit._check_cleanup(output / "cleanup.json", result["supervision_result"],
        runtime, environment, receiver_locations["wrapper_argv"], argv, output / "run.log", 7200,
        calibration, checker)
    need(terminal["command_result"]["exit_code"] == 0
         and terminal["command_result"]["actual_process_returncode"] == 0
         and terminal["command_result"]["timed_out"] is False, "retained application did not terminate successfully")
    record = bundle.json("application.execution.json", result["record_sha256"])
    q.observed_methods(frozen["test_methods"]["application"], record)
    need(type(result["method_count"]) is int and result["method_count"] == len(record["outcomes"]),
         "retained application method count differs")
    method_evidence = {name: {"local_outcome": outcome, "skip_reason": None,
        "origin": "RETAINED_APPLICATION_V4_ORIGINAL_FROZEN_RUNTIME", "area": "application",
        "method_observation_supported": True, "terminal_execution_supported": True,
        "complete_v2_runtime_bound": True, "origin_freeze_sha256": freeze_sha256,
        "runtime_sha256": digest(q.canonical(runtime)), "record_sha256": result["record_sha256"],
        "terminal_cleanup_sha256": terminal["sha256"]} for name, outcome in record["outcomes"].items()}
    return {"format": FORMAT, "status": "RETAINED_APPLICATION_V4_OBSERVATIONS_RECONCILED",
        "area": "application", "source": source, "method_evidence": method_evidence,
        "origin_freeze_sha256": freeze_sha256, "actual_runtime": runtime,
        "actual_runtime_sha256": digest(q.canonical(runtime)),
        "evidence_manifest_sha256": bundle.manifest_sha256, "verified_input_sha256": dict(bundle.read_pins),
        "complete_v2_runtime_bound": True, "terminal": terminal, "attempt_history": result,
        "historical_launcher_lock_records": {"launch": launch.get("launcher_lock"), "terminal": result.get("launcher_lock")},
        "current_lock_inode_verified": False, "fresh_execution_in_this_receiver": False,
        "original_v2_verdict_preserved": True, **DENIALS}
