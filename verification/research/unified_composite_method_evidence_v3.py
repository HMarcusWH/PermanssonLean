"""Receiver-side PR method evidence reconciliation, candidate v3.

This additive diagnostic does not change v2's execution verdict, the source
freeze, mandatory inventories, the historical case intake or release policy.
It observes a complete exact local method vector with the two expected hosted
skips, and obtains their scoped evidence from the genuine hosted research job.
A receiver-selected digest pins the detached local qualification report; it is
not a GitHub attestation of local execution. Compiler and other qualification
lanes remain separate. Only the CLI's actual receiver run may produce a real
observation; tests of the pure helpers use synthetic fixtures.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

FORMAT = "Permansson.UnifiedCompositeMethodObservationCandidate.v3"
METHOD_FORMAT = "Permansson.UnifiedTestMethods.v2"
SELECTION_FORMAT = "Permansson.UnifiedCompositeMethodSelectionCandidate.v3"
REPOSITORY = "HMarcusWH/PermanssonLean"
HOSTED = {
    "test_assurance_qualification.AssuranceQualification.test_source_bound_hosted_qualification":
        "PROVIDER_ASSURANCE_QUALIFICATION",
    "test_native_qualification_receipt.NativeQualificationContextTests.test_ci_qualification":
        "NATIVE_FINITE_QUALIFICATION",
}
AREAS = ("research", "application")
DENIALS = {"local_complete": False, "full_source_qualification_complete": False,
           "release_complete": False, "independent_acceptance": False,
           "production_qualified": False, "publication_authorized": False,
           "release_authorized": False, "historical_case_intake_authorized": False}
SOURCE = re.compile(r"[0-9a-f]{40}\Z")
DIGEST = re.compile(r"[0-9a-f]{64}\Z")
METHOD = re.compile(r"[A-Za-z_][A-Za-z0-9_.]*\.test_[A-Za-z0-9_]+\Z")
STAMP = re.compile(r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z (.*)$")
STEP = "##[group]Run python3 -m unittest discover -s verification/research -p 'test_*.py' -v"
METHOD_LINE = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*) \(([A-Za-z_][A-Za-z0-9_.]*)\)(?: \.\.\.|$)")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return sha256(raw).hexdigest()


def read_json(raw):
    def pairs(items):
        obj = {}
        for k, v in items:
            need(k not in obj, "duplicate JSON key: " + k)
            obj[k] = v
        return obj
    def invalid_constant(value):
        raise ValueError("nonfinite JSON value: " + value)
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=invalid_constant)


def fields(value, names, message):
    need(type(value) is dict and set(value) == set(names.split()), message)
    return value


def valid_id(value, pattern):
    return type(value) is str and pattern.fullmatch(value) is not None


def ids(value):
    need(type(value) is list and value and all(valid_id(x, METHOD) for x in value),
         "invalid method inventory")
    need(len(value) == len(set(value)), "duplicate method identity")
    return set(value)


def method_partition(expected, records):
    """Check literal identities and local outcomes without promoting skips."""
    need(type(expected) is dict and set(expected) == set(AREAS)
         and type(records) is dict and set(records) == set(AREAS), "both method areas required")
    research = ids(expected["research"])
    need(set(HOSTED) <= research, "fixed hosted-only requirements missing from scope")
    need(not (set(HOSTED) & ids(expected["application"])), "hosted method in application scope")
    result = {}
    for area in AREAS:
        record = fields(records[area], "format discovered outcomes errors", "wrong local method record shape")
        need(record["format"] == METHOD_FORMAT and ids(record["discovered"]) == ids(expected[area]),
             "local discovery differs from frozen method identities")
        need(type(record["outcomes"]) is dict and set(record["outcomes"]) == set(expected[area])
             and type(record["errors"]) is list and not record["errors"],
             "missing method outcomes or recorded errors")
        deferred = set(HOSTED) if area == "research" else set()
        need(all(record["outcomes"][m] == ("SKIPPED" if m in deferred else "PASS")
                 for m in expected[area]), "unexpected local failure, skip or hosted substitution")
        result[area] = {m: {"local_outcome": record["outcomes"][m],
                            "required_origin": "HOSTED_RESEARCH_JOB" if m in deferred else "LOCAL_REPLAY"}
                        for m in expected[area]}
    return result


def parse_hosted_log(raw, research, context):
    """Parse the selected research step; does NOT authenticate the log origin.

    Nested unittest suites can repeat names and emit separate OK lines. Require
    the one complete outer footer, every frozen method's start, and exactly
    one structured receipt for each fixed hosted-only method. The receipt must
    follow its method start and its terminal standalone 'ok' line.
    """
    expected = ids(research)
    need(set(HOSTED) <= expected, "hosted-only requirements missing")
    need(type(raw) is bytes and 0 < len(raw) <= 128_000_000, "invalid hosted log size")
    payload = []
    lines = raw.decode("utf-8-sig", errors="strict").split("\n")
    if lines[-1] == "":
        lines.pop()
    for line in lines:
        match = STAMP.fullmatch(line.removesuffix("\r").removeprefix("\ufeff"))
        need(match is not None, "unrecognized hosted log framing")
        payload.append(match.group(1))
    starts = [i for i, line in enumerate(payload) if line == STEP]
    need(len(starts) == 1, "missing or ambiguous research step")
    start = starts[0]
    end = next((i for i in range(start + 1, len(payload)) if payload[i].startswith("##[group]Run ")), len(payload))
    step = payload[start + 1:end]
    footer_re = re.compile(r"Ran " + str(len(expected)) + r" tests in [0-9]+(?:\.[0-9]+)?s\Z")
    footers = [i for i, line in enumerate(step) if footer_re.fullmatch(line)]
    need(len(footers) == 1, "missing or ambiguous full research suite footer")
    footer = footers[0]
    tail = [line for line in step[footer + 1:] if line.strip()]
    need(tail and tail[0] == "OK", "full research suite did not report unqualified OK")
    method_starts = {}
    for i, line in enumerate(step[:footer]):
        match = METHOD_LINE.match(line)
        if match and match.group(2).rsplit(".", 1)[-1] == match.group(1):
            method_starts.setdefault(match.group(2), []).append(i)
    need(expected <= set(method_starts), "hosted log omits a frozen method")
    observed = {}
    hosted_positions = {}
    for method, prefix in HOSTED.items():
        positions = [i for i, line in enumerate(step) if line.startswith(prefix + " ")]
        need(len(positions) == 1, "missing or duplicate hosted receipt: " + prefix)
        pos = positions[0]
        need(len(method_starts[method]) == 1 and method_starts[method][0] < pos < footer
             and pos > 0 and step[pos - 1] == "ok", "hosted receipt outside completed method")
        report = read_json(step[pos][len(prefix) + 1:].encode("utf-8"))
        need(type(report) is dict and report.get("context") == context
             and report.get("independent_acceptance") is False,
             "hosted report has foreign context or authority")
        if prefix == "PROVIDER_ASSURANCE_QUALIFICATION":
            need(report.get("unselected") == [] and report.get("release_authority") is False
                 and report.get("foreign_native_execution") == "REQUIRES_SEPARATE_PROVIDER_REPLAY",
                 "provider report selection or authority differs")
        observed[method] = report
        hosted_positions[method] = (method_starts[method][0], pos)
    first, second = sorted(hosted_positions.values())
    need(first[1] < second[0], "hosted method receipt intervals overlap")
    return observed


def selection(raw, expected_sha256):
    need(valid_id(expected_sha256, DIGEST) and digest(raw) == expected_sha256,
         "receiver selection digest differs")
    value = fields(read_json(raw), "format repository pull_request head tree base synthetic run qualification_sha256",
                   "invalid receiver selection fields")
    need(value["format"] == SELECTION_FORMAT and value["repository"] == REPOSITORY,
         "invalid receiver selection format or repository")
    need(all(valid_id(value[k], SOURCE) for k in ("head", "tree", "base", "synthetic"))
         and valid_id(value["qualification_sha256"], DIGEST), "invalid source or evidence digest")
    run = fields(value["run"], "run_id run_attempt check_run_id", "invalid run identity fields")
    need(all(type(i) is int and 0 < i < 2**53 for i in [value["pull_request"], *run.values()]),
         "invalid PR or run identity")
    return value


def _read(path, limit, pin=None):
    path = Path(path).absolute()
    need(path == path.resolve(strict=True) and path.is_file() and 0 < path.stat().st_size <= limit,
         "regular bounded evidence file required: " + str(path))
    with path.open("rb") as handle:
        raw = handle.read(limit + 1)
    need(0 < len(raw) <= limit, "empty or oversized evidence")
    if pin is not None:
        need(valid_id(pin, DIGEST) and digest(raw) == pin, "evidence digest differs: " + str(path))
    return raw


def local_records(root, selected, policy_raw, q):
    """Bind original v2 method evidence; do not infer Lean or full-source success."""
    source = {"commit": selected["head"], "tree": selected["tree"]}
    policy = read_json(policy_raw)
    q.clean_source(q.ROOT, source["commit"], source["tree"])
    run_raw = _read(root / "run/qualification.json", 64_000_000, selected["qualification_sha256"])
    run = read_json(run_raw)
    need(run.get("format") == q.REPORT and run.get("source") == source and run.get("phase") == "all"
         and run.get("authority") == q.AUTHORITY and run.get("local_complete") is False
         and run.get("release_complete") is False and "control_execution_sha256" not in run
         and run.get("status") == "LOCAL_OBSERVATIONS_EXTERNAL_GATES_OUTSTANDING",
         "not an original blocked v2 all-phase run at the selected head")
    frozen_raw = _read(root / "freeze/freeze.json", 128_000_000, run["freeze_sha256"])
    frozen = q.verify_freeze(read_json(frozen_raw), check_source=False)
    need(frozen["source"] == source and frozen["scope_sha256"] == digest(policy_raw)
         and frozen["test_methods"] == policy["test_methods"]
         and frozen["sources"] == q.source_inventory(q.ROOT, source["commit"]),
         "frozen source, selection or tracked bytes differ")
    need(set(run["observations"]) == {*q.TARGETS, "kernel_types", *AREAS}
         and set(run["external_gates"]) == set(q.EXTERNAL_GATES), "incomplete all-phase observation")
    # Deliberately retain these as references only. The full compiler evidence
    # needs the existing separate receiving verifier before a new source gate.
    records, hashes = {}, {}
    for area in AREAS:
        obs = run["observations"][area]
        expected_status, expected_exit = ("FAILED_OR_BLOCKED", 1) if area == "research" else ("PASS", 0)
        need(obs.get("status") == expected_status and type(obs.get("exit_code")) is int
             and obs["exit_code"] == expected_exit, "local execution state differs: " + area)
        raw = _read(root / f"run/{area}.execution.json", 32_000_000, obs["record_sha256"])
        records[area] = read_json(raw)
        log = _read(root / f"run/{area}.log", 128_000_000, obs["log_sha256"])
        need(type(obs.get("method_count")) is int and obs["method_count"] == len(policy["test_methods"][area]),
             "local observation count differs")
        hashes[area] = {"record_sha256": digest(raw), "log_sha256": digest(log)}
    partition = method_partition(policy["test_methods"], records)
    return partition, {"qualification_sha256": digest(run_raw), "freeze_sha256": digest(frozen_raw),
                       "scope_sha256": digest(policy_raw), "areas": hashes}, policy


def verify_pr_context(api, selected, intake):
    """Bind a live, unmerged PR to the exact latest successful research event."""
    pr = api.json("/pulls/" + str(selected["pull_request"]))
    need(pr["number"] == selected["pull_request"] and pr["state"] == "open" and pr["merged"] is False
         and pr["base"]["ref"] == "main" and pr["base"]["repo"]["full_name"] == REPOSITORY
         and pr["head"]["repo"]["full_name"] == REPOSITORY and pr["head"]["sha"] == selected["head"]
         and pr["base"]["sha"] == selected["base"] and pr["merge_commit_sha"] == selected["synthetic"],
         "PR moved, merged or differs from receiver selection")
    observed = intake._run_context(api, "pull_request", selected["run"], selected["head"])
    context = observed["context"]
    need(context["pr_number"] == selected["pull_request"] and context["head_sha"] == selected["head"]
         and context["base_sha"] == selected["base"] and context["checked_sha"] == selected["synthetic"]
         and context["checked_tree"] == selected["tree"], "hosted source context differs")
    for oid in (selected["head"], selected["synthetic"]):
        obj = api.json("/git/commits/" + oid)
        need(obj["sha"] == oid and obj["tree"]["sha"] == selected["tree"], "foreign Git object tree")
        if oid == selected["synthetic"]:
            need([p["sha"] for p in obj["parents"]] == [selected["base"], selected["head"]],
                 "synthetic merge parents differ")
    return observed


def observe(api, selected, selection_pin, root):
    """Use actual repository verifiers and authenticated PR evidence.

    This is a staged receiver entry, not an accepted historical-review or
    release gate. It needs a genuine clean checkout with the exact source
    selection and all v2 local evidence. No local or hosted result is invented.
    """
    from verification.research import unified_integration_qualification as q
    from verification.research import historical_case_review_intake_v2 as intake
    from verification.research import assurance_qualification as assurance
    from verification.research.composition import native_qualification as native
    from verification.research.unified_scope_catalog_v2 import selected_controls
    from verification.integrity.ci_context import CheckContext
    from verification.integrity.git_objects import GitRepo

    policy_raw = (q.AREA / "qualification_scope.v2.json").read_bytes()
    partition, local, policy = local_records(Path(root), selected, policy_raw, q)
    controls = selected_controls(policy)
    before = verify_pr_context(api, selected, intake)
    context = dict(before["context"])
    need(context.pop("format") == "Permansson.Hardening.CIContext.v1", "wrong source artifact format")
    raw_log = api.bytes(f"/actions/jobs/{before['job_id']}/logs")
    hosted = parse_hosted_log(raw_log, policy["test_methods"]["research"], context)
    repo = GitRepo(q.ROOT)
    try:
        current = CheckContext(REPOSITORY, context["accepted_release"], selected["head"], selected["tree"], "local")
        provider_method, native_method = tuple(HOSTED)
        provider = assurance.compare_pr(repo, current, hosted[provider_method], selected["head"],
                                       assurance.file_sha(assurance.REGISTRY), assurance.read_registry()["scenarios"])
        scope_raw = native.SCOPE.read_bytes()
        scope = read_json(scope_raw)
        finite = native.replay_context(repo, current, hosted[native_method], selected["head"],
                                       digest(scope_raw), scope["mandatory_tests"])
        need(provider["same_tree"] is True and finite["same_tree"] is True, "hosted receipt comparison failed")
    finally:
        repo.close()
    need(verify_pr_context(api, selected, intake) == before, "hosted context changed during observation")
    q.clean_source(q.ROOT, selected["head"], selected["tree"])
    need((q.AREA / "qualification_scope.v2.json").read_bytes() == policy_raw, "selection changed")
    # Origins are literal. A hosted observation is not a rewritten local PASS.
    for area, methods in partition.items():
        for method, row in methods.items():
            row["method_observed"] = True
            if area == "research" and method in HOSTED:
                row["hosted_report_sha256"] = digest(q.canonical(hosted[method]))
    # Map source-selected control references with origins, not the old all-PASS
    # control_execution.v2 format. Preserve every partial/kernel limitation.
    mapped = []
    for row in controls:
        item = {"id": row["id"], "mapping_status": row["status"],
                "independent_acceptance": False}
        for field in ("actual_tests", "supporting_tests"):
            item[field] = [{**test, **partition[test["area"]][test["method"]]} for test in row[field]]
        if row.get("runtime_kernel_harness"):
            item["real_kernel_observation_required"] = True
        mapped.append(item)
    result = {"format": FORMAT, "status": "METHOD_EVIDENCE_OBSERVED_OTHER_GATES_OUTSTANDING",
            "source": {"commit": selected["head"], "tree": selected["tree"]},
            "receiver_selection_sha256": selection_pin, "local_evidence": local,
            "hosted_context": before, "hosted_log_sha256": digest(raw_log),
            "hosted_report_comparisons": {"provider": provider, "native": finite},
            "method_evidence": partition, "control_crosswalk_sha256": policy["control_crosswalk_sha256"],
            "control_method_references": mapped,
            "local_provenance": "RECEIVER_PINNED_DETACHED_BYTES_NOT_HOSTED_ATTESTATION",
            "compiler_qualification": "SEPARATE_RECEIVER_VERIFICATION_REQUIRED",
            "merged_source_qualification": "NOT_IMPLEMENTED_IN_THIS_PR_HEAD_CANDIDATE", **DENIALS}
    return result, raw_log, hosted


def write_observation(output, result, raw_log, hosted, canonical):
    """Retain the original log and parsed receipts; write summary last."""
    need(result.get("hosted_log_sha256") == digest(raw_log) and set(hosted) == set(HOSTED),
         "hosted output bytes differ from observation")
    receipt_bytes = {}
    for method, prefix in HOSTED.items():
        raw = canonical(hosted[method])
        need(result["method_evidence"]["research"][method]["hosted_report_sha256"] == digest(raw),
             "hosted receipt differs before retention")
        receipt_bytes[prefix.lower() + ".json"] = raw
    need(all(result.get(key) is False for key in DENIALS), "candidate authority ceiling changed")
    output = Path(output)
    output.mkdir(exist_ok=False)
    (output / "hosted-research.log").write_bytes(raw_log)
    for name, raw in receipt_bytes.items():
        (output / name).write_bytes(raw)
    with (output / "observation.json").open("xb") as stream:
        stream.write(canonical(result) + b"\n")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selection", required=True, type=Path)
    parser.add_argument("--selection-sha256", required=True)
    parser.add_argument("--evidence", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    import os
    from verification.research import unified_integration_qualification as q
    token = os.environ.get("GITHUB_TOKEN")
    need(bool(token), "receiver requires read-only GitHub access")
    selected = selection(_read(args.selection, 262144), args.selection_sha256)
    output = q.external_output(args.output)
    sys.path.insert(0, str(q.ROOT / "verification/application_successor"))
    sys.path.insert(0, str(q.ROOT / "apps/permansson/application-successor/src"))
    from release_gate import GitHub
    result, raw_log, hosted = observe(GitHub(REPOSITORY, token), selected, args.selection_sha256, args.evidence)
    write_observation(output, result, raw_log, hosted, q.canonical)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
