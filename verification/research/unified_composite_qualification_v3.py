"""Additive receiver contract for literal local and authenticated hosted evidence.

No v2 execution record is rewritten.  Whole-module origins are chosen by the
receiver; every supplied attempt remains in history.  Source-only campaigns
can establish observations but cannot discharge a complete frozen runtime
gate.  A historical intake requires the distinct actual-merged-main lane.
"""
from __future__ import annotations

from collections import Counter
import argparse
import os
from pathlib import Path
import re
import sys

try:
    from . import unified_composite_method_evidence_v3 as method
    from . import unified_composite_compiler_evidence_v3 as compiler
    from . import unified_segmented_method_evidence_v3 as segments
except ImportError:
    import unified_composite_method_evidence_v3 as method
    import unified_composite_compiler_evidence_v3 as compiler
    import unified_segmented_method_evidence_v3 as segments

need, digest, canonical, parse = compiler.need, compiler.digest, compiler.canonical, compiler.parse
FORMAT = "Permansson.UnifiedCompositeQualification.v3"
SELECTION = "Permansson.UnifiedCompositeSelection.v3"
LANES = {"PR_HEAD", "ACTUAL_MERGED_MAIN"}
FROZEN_ORIGINS = {"FROZEN_RUNTIME_CAMPAIGN", "FROZEN_RUNTIME_TERMINAL_PREFIX"}
AUTHORITY = {"independent_acceptance": False, "release_authorized": False,
             "production_qualified": False, "publication_authorized": False}


def select(raw, pin):
    need(compiler.valid(pin) and digest(raw) == pin, "receiver selection bytes differ")
    value = parse(raw)
    method.fields(value, "format repository lane pull_request head_sha base_sha synthetic_sha "
                  "source_commit source_tree pr_run push_run source_author_ids qualification_sha256 "
                  "local_manifest_sha256 method_origin_selection method_sources retained_prefix_history", "wrong composite selection fields")
    need(value["format"] == SELECTION and value["repository"] == method.REPOSITORY
         and value["lane"] in LANES, "invalid composite selection")
    need(all(compiler.valid(value[k], compiler.OID) for k in
             ("head_sha", "base_sha", "synthetic_sha", "source_commit", "source_tree"))
         and all(compiler.valid(value[k]) for k in ("qualification_sha256", "local_manifest_sha256")),
         "invalid selected source or detached evidence digest")
    runs = [value["pr_run"]]
    if value["lane"] == "PR_HEAD":
        need(value["push_run"] is None and value["source_commit"] == value["head_sha"],
             "PR head is not an actual merged-main source")
    else:
        need(value["source_commit"] not in (value["head_sha"], value["synthetic_sha"]),
             "actual merge identity is conflated with head or synthetic merge")
        runs.append(value["push_run"])
    numbers = [value["pull_request"]]
    for row in runs:
        method.fields(row, "run_id run_attempt check_run_id", "wrong hosted run identity")
        numbers.extend(row.values())
    need(all(type(v) is int and 0 < v < 2**53 for v in numbers), "invalid numeric event identity")
    if len(runs) == 2:
        need(all(runs[0][k] != runs[1][k] for k in ("run_id", "check_run_id")), "conflated PR/push checks")
    authors = value["source_author_ids"]
    need(type(authors) is list and authors and len(authors) == len(set(authors))
         and all(type(v) is str and re.fullmatch(r"[a-z0-9][a-z0-9-]{0,38}", v) for v in authors),
         "explicit canonical source authors required")
    need(type(value["method_sources"]) is dict
         and type(value["method_origin_selection"]) is dict
         and set(value["method_origin_selection"]) == set(method.AREAS), "invalid origin selection")
    retained = value["retained_prefix_history"]
    if retained is not None:
        method.fields(retained, "checkpoint_sha256 evidence_sha256 auditor_sha256", "invalid retained prefix selection")
        need(retained == {"checkpoint_sha256": "4f67c1ab80bd80671509c36944d72cfb233b4d8335f46a8d3f20628e07df987a",
                          "evidence_sha256": "f1ed4eb3470a1c4a1de8bd0ebf8b1df712ea93474dbf5001f2842a6e938ce136",
                          "auditor_sha256": segments.PREFIX_AUDITOR_SHA256}, "unknown retained archive origin")
    for ident, spec in value["method_sources"].items():
        need(type(ident) is str and re.fullmatch(r"[a-z][a-z0-9_]{0,63}", ident)
             and ident not in ("original_application", "original_research", "inherited_prefixes"), "invalid origin identity")
        fields = "kind manifest_sha256 manifest_name cleanup_locations harness_sha256"
        if spec.get("kind") in FROZEN_ORIGINS:
            fields += " freeze_manifest_sha256 freeze_sha256"
        method.fields(spec, fields, "wrong method source fields")
        need(spec["kind"] in FROZEN_ORIGINS | {"SOURCE_BOUND_CAMPAIGN", "RETAINED_APPLICATION_V4"}
             and compiler.valid(spec["manifest_sha256"])
             and compiler.valid(spec["harness_sha256"]), "unsupported or unpinned method source")
        if spec["kind"] in FROZEN_ORIGINS:
            need(compiler.valid(spec["freeze_manifest_sha256"]) and compiler.valid(spec["freeze_sha256"]),
                 "full frozen origin evidence is not receiver-pinned")
        compiler.relative_name(spec["manifest_name"])
    return value


def authenticate_context(api, selected, intake):
    if selected["lane"] == "PR_HEAD":
        baseline = {"pull_request": selected["pull_request"], "head": selected["head_sha"],
                    "base": selected["base_sha"], "synthetic": selected["synthetic_sha"],
                    "tree": selected["source_tree"], "run": selected["pr_run"]}
        return {"pull_request": method.verify_pr_context(api, baseline, intake), "push": None}
    contexts = intake.provenance(api, selected)
    left, right = contexts["pull_request"]["context"], contexts["push"]["context"]
    need(left["checked_sha"] == selected["synthetic_sha"] and left["base_sha"] == selected["base_sha"]
         and right["checked_sha"] == selected["source_commit"], "merged source context differs from receiver selection")
    return contexts


def authenticate_hosted(api, selected, policy, *, q=None):
    """Use existing live GitHub origin and real Git object authenticators."""
    if q is None:
        from verification.research import unified_integration_qualification as q
    from verification.research import historical_case_review_intake_v2 as intake
    from verification.research import assurance_qualification as assurance
    from verification.research.composition import native_qualification as native
    from verification.integrity.ci_context import CheckContext
    from verification.integrity.git_objects import GitRepo
    before = authenticate_context(api, selected, intake)
    logs, receipts = {}, {}
    for event in ("pull_request", "push"):
        if before[event] is None:
            continue
        ctx = dict(before[event]["context"])
        need(ctx.pop("format") == "Permansson.Hardening.CIContext.v1", "wrong source context format")
        raw = api.bytes(f"/actions/jobs/{before[event]['job_id']}/logs")
        logs[event] = {"sha256": digest(raw), "bytes": len(raw)}
        receipts[event] = method.parse_hosted_log(raw, policy["test_methods"]["research"], ctx)
    event = "push" if selected["lane"] == "ACTUAL_MERGED_MAIN" else "pull_request"
    ctx = dict(before[event]["context"])
    ctx.pop("format")
    current = (CheckContext(**ctx) if event == "push" else CheckContext(
        method.REPOSITORY, ctx["accepted_release"], selected["source_commit"], selected["source_tree"], "local"))
    repo = GitRepo(q.ROOT)
    try:
        provider_id, native_id = tuple(method.HOSTED)
        provider = assurance.compare_pr(repo, current, receipts["pull_request"][provider_id],
            selected["head_sha"], assurance.file_sha(assurance.REGISTRY), assurance.read_registry()["scenarios"])
        scope_raw = native.SCOPE.read_bytes()
        scope = parse(scope_raw)
        finite = native.replay_context(repo, current, receipts["pull_request"][native_id],
            selected["head_sha"], digest(scope_raw), scope["mandatory_tests"])
        need(provider["same_tree"] is True and finite["same_tree"] is True
             and (event != "push" or finite["actual_main_push"] is True),
             "actual source objects or hosted comparisons disagree")
    finally:
        repo.close()
    need(authenticate_context(api, selected, intake) == before, "hosted identities changed during observation")
    return {"format": "Permansson.CompositeHostedEvidence.v3", "lane": selected["lane"],
        "source": {"commit": selected["source_commit"], "tree": selected["source_tree"]},
        "contexts": before, "job_logs": logs, "literal_receipts": receipts,
        "comparisons": {"provider": provider, "native": finite},
        "hosted_pass_methods": sorted(method.HOSTED), "authority": dict(AUTHORITY)}


def original_method_origins(bundle, qualification_pin, source, q=None):
    """Consume actual original records; partial/failing records stay in history."""
    q, run, frozen, policy = compiler.verify_original_source(bundle, qualification_pin, source, q)
    packets, history = {}, {"qualification_sha256": qualification_pin,
        "original_v2_verdict": {k: run[k] for k in ("local_complete", "release_complete", "status")},
        "observations": run["observations"], "external_gates": run["external_gates"],
        "available_method_records": {}, "raw_log_sha256": {}}
    for area in method.AREAS:
        observation = run["observations"].get(area)
        if observation and observation.get("log_sha256"):
            history["raw_log_sha256"][area] = digest(bundle.read(f"run/{area}.log", observation["log_sha256"]))
        if not observation or not observation.get("record_sha256"):
            continue
        record = bundle.json(f"run/{area}.execution.json", observation["record_sha256"])
        log = bundle.read(f"run/{area}.log", observation["log_sha256"])
        history["available_method_records"][area] = {"record": record, "observation": observation}
        if (type(record) is not dict or set(record) != {"format", "discovered", "outcomes", "errors"}
                or record["format"] != "Permansson.UnifiedTestMethods.v2"
                or type(record["outcomes"]) is not dict or type(record["errors"]) is not list):
            raise ValueError("original method record schema differs")
        segments.exact_ids(policy["test_methods"][area], record["discovered"])
        if set(record["outcomes"]) != set(record["discovered"]) or record["errors"]:
            continue
        required = {m: "SKIPPED" if m in method.HOSTED else "PASS" for m in record["discovered"]}
        if record["outcomes"] != required:
            continue
        need(observation["status"] == ("PASS" if area == "application" else "FAILED_OR_BLOCKED")
             and type(observation["exit_code"]) is int
             and observation["exit_code"] == (0 if area == "application" else 1)
             and observation["method_count"] == len(record["discovered"]), "original method process state differs")
        if area == "application":
            q.observed_methods(policy["test_methods"][area], record)
        else:
            text = log.decode("utf-8", errors="strict")
            for name, reason in segments.EXPECTED_SKIPS.items():
                literal = f"{name.rsplit('.', 1)[-1]} ({name}) ... skipped {reason!r}"
                need(sum(line == literal for line in text.splitlines()) == 1,
                     "expected original local skip reason is absent or ambiguous")
        evidence = {m: {"local_outcome": status, "skip_reason": segments.EXPECTED_SKIPS.get(m),
            "origin": "ORIGINAL_V2_METHOD_OBSERVATION", "area": area,
            "method_observation_supported": True, "complete_v2_runtime_bound": True,
            "terminal_execution_supported": True, "origin_freeze_sha256": run["freeze_sha256"],
            "runtime_sha256": digest(q.canonical(frozen["runtime"])),
            "record_sha256": observation["record_sha256"], "log_sha256": observation["log_sha256"]}
            for m, status in record["outcomes"].items()}
        packets["original_" + area] = {"area": area, "method_evidence": evidence,
            "source": source, "origin_freeze_sha256": run["freeze_sha256"]}
    return packets, history, frozen, policy


def reconcile_origins(policy, packets, choices, hosted, compiler_evidence, frozen_origins=None):
    """A deterministic whole-module join over independently verified inputs.

    This pure combiner is not an evidence authenticator.  The public observe()
    entry builds every packet from receiver-pinned raw inputs first.
    """
    need(type(choices) is dict and set(choices) == set(method.AREAS), "both origin selections required")
    matrix, missing, issues = {}, [], []
    for area in method.AREAS:
        expected = policy["test_methods"][area]
        segments.exact_ids(expected, expected)
        modules = {m.split(".")[0] for m in expected}
        need(type(choices[area]) is dict and set(choices[area]) <= modules, "foreign selected module")
        matrix[area] = {}
        for module in sorted(modules):
            ids = [m for m in expected if m.split(".")[0] == module]
            ident = choices[area].get(module)
            packet = packets.get(ident)
            if packet is None:
                need(ident is None, "selected evidence origin is unavailable")
                missing.extend({"area": area, "method": m} for m in ids)
                continue
            need(packet["area"] == area, "cross-area evidence origin")
            members = {m for m in packet["method_evidence"] if m.split(".")[0] == module}
            need(members == set(ids), "selected origin splits a whole test module")
            for name in ids:
                literal = dict(packet["method_evidence"][name])
                need(literal.get("local_outcome") in segments.OUTCOMES, "invalid literal local outcome")
                expected_outcome = "SKIPPED" if name in method.HOSTED and area == "research" else "PASS"
                eligible = (literal.get("method_observation_supported") is True
                            and literal["local_outcome"] == expected_outcome)
                if expected_outcome == "SKIPPED":
                    eligible = (eligible and literal.get("skip_reason") == segments.EXPECTED_SKIPS[name]
                                and hosted is not None and name in hosted["hosted_pass_methods"])
                    literal["required_origin"] = "HOSTED_RESEARCH_JOB"
                    literal["hosted_pass_observed"] = hosted is not None and name in hosted["hosted_pass_methods"]
                else:
                    literal["required_origin"] = "LOCAL_REPLAY"
                if not eligible:
                    issues.append({"area": area, "method": name, "origin": ident,
                                   "reason": "MISSING_OR_UNEXPECTED_REQUIRED_LITERAL_OBSERVATION"})
                literal.update(selected_origin=ident, required_observation_supported=eligible)
                matrix[area][name] = literal
    all_rows = [r for area in matrix.values() for r in area.values()]
    complete_methods = not missing and not issues
    if frozen_origins is None:
        frozen_origins = {compiler_evidence["freeze_sha256"]: {"runtime_sha256": compiler_evidence.get("runtime_sha256")}}
    def bound(row):
        origin = frozen_origins.get(row.get("origin_freeze_sha256"))
        return (row.get("complete_v2_runtime_bound") is True and origin is not None
                and row.get("terminal_execution_supported") is True
                and compiler.valid(row.get("runtime_sha256"))
                and row.get("runtime_sha256") == origin["runtime_sha256"])
    runtime_bound = complete_methods and all(bound(row) for row in all_rows)
    return {"method_evidence": matrix, "missing_methods": missing, "method_issues": issues,
        "method_observation_complete": complete_methods,
        "complete_frozen_runtime_binding": runtime_bound,
        "selected_method_counts": {a: len(rows) for a, rows in matrix.items()},
        "literal_outcome_counts": {a: dict(Counter(r["local_outcome"] for r in rows.values()))
                                   for a, rows in matrix.items()}}


def control_dispositions(policy, matrix, *, rows=None, kernel_ids=None):
    if rows is None:
        from verification.research.unified_scope_catalog_v2 import selected_controls, KERNEL_DISCRIMINATORS
        rows, kernel_ids = selected_controls(policy), KERNEL_DISCRIMINATORS
    need(len(rows) == len(policy["control_ids"]) == 186
         and [r["id"] for r in rows] == policy["control_ids"]
         and len(set(policy["control_ids"])) == 186, "mandatory control inventory differs")
    output = []
    for row in rows:
        item = {k: row[k] for k in ("id", "package", "scope", "requirement")}
        item["mapping_status"] = row["status"]
        for field in ("actual_tests", "supporting_tests"):
            item[field] = [{**ref, **matrix.get(ref["area"], {}).get(ref["method"],
                {"local_outcome": None, "required_observation_supported": False,
                 "origin": "MISSING"})} for ref in row[field]]
        all_present = all(r["required_observation_supported"] is True
                          for f in ("actual_tests", "supporting_tests") for r in item[f])
        gate = ("REAL_KERNEL_OBSERVATION_REQUIRED" if row["id"] in kernel_ids else
                "PARTIAL_METHODS_OBSERVED_REVIEW_REQUIRED" if row["status"] ==
                "PARTIAL_AUTOMATED_CONTROL_WITH_SEPARATE_REVIEW" else "MAPPED_METHODS_OBSERVED")
        item.update(status=gate if all_present else "REQUIRED_METHOD_OBSERVATIONS_MISSING",
                    separate_gate=gate, method_references_complete=all_present,
                    real_kernel_observation_required=row["id"] in kernel_ids,
                    independent_review_required=gate == "PARTIAL_METHODS_OBSERVED_REVIEW_REQUIRED",
                    independent_acceptance=False, release_authorized=False)
        output.append(item)
    return {"format": "Permansson.UnifiedControlDispositions.v3",
        "control_crosswalk_sha256": policy["control_crosswalk_sha256"], "rows": output,
        "authority": dict(AUTHORITY)}


def observe(api, selection_raw, selection_pin, local_bundle, source_locations,
            *, auditor_path, supervisor_path, harness_paths, frozen_bundles=None, prefix_history_paths=None, q=None):
    """Public receiving entry: recompute from raw evidence, never trust derived PASS flags."""
    selected = select(selection_raw, selection_pin)
    need(local_bundle.manifest_sha256 == selected["local_manifest_sha256"], "local manifest selection differs")
    source = {"commit": selected["source_commit"], "tree": selected["source_tree"]}
    compiled = compiler.verify_detached_compiler(local_bundle, selected["qualification_sha256"], source, q)
    packets, original_history, frozen, policy = original_method_origins(
        local_bundle, selected["qualification_sha256"], source, q)
    frozen_origins = {compiled["freeze_sha256"]: {
        "source": source, "runtime_sha256": compiled["runtime_sha256"],
        "scope_sha256": frozen["scope_sha256"], "kernel_fingerprints": frozen["kernel_fingerprints"],
        "evidence": "COMPLETE_ORIGINAL_COMPILER_AND_FROZEN_ORIGIN_VERIFIED",
        "compiled_closure_sha256": frozen["compiled_closure_sha256"]}}
    need(set(source_locations) == set(selected["method_sources"])
         and set(harness_paths) == set(selected["method_sources"]), "method source locations differ from selection")
    histories = {"original": original_history}
    if selected["retained_prefix_history"] is not None:
        method.fields(prefix_history_paths, "checkpoint evidence auditor", "selected retained history locations required")
        retained = segments.verify_inherited_prefix_archives(prefix_history_paths["checkpoint"],
            prefix_history_paths["evidence"], prefix_history_paths["auditor"], frozen, q)
        packets["inherited_prefixes"], histories["inherited_prefixes"] = retained, retained
    else:
        need(prefix_history_paths is None, "unselected retained history supplied")
    frozen_bundles = {} if frozen_bundles is None else frozen_bundles
    need(set(frozen_bundles) == {ident for ident, spec in selected["method_sources"].items()
                               if spec["kind"] in FROZEN_ORIGINS},
         "full frozen origin bundles differ from explicit receiver selection")
    for ident, spec in selected["method_sources"].items():
        bundle = compiler.EvidenceBundle(source_locations[ident], spec["manifest_sha256"], spec["manifest_name"])
        if spec["kind"] == "RETAINED_APPLICATION_V4":
            need(spec["harness_sha256"] == digest(compiler.read_regular(harness_paths[ident]))
                 == digest(bundle.read("producer.py")), "retained producer selection differs")
            packet = segments.verify_retained_application(bundle, frozen, compiled["freeze_sha256"],
                spec["cleanup_locations"], auditor_path, supervisor_path, q)
            packets[ident], histories[ident] = packet, packet
            continue
        origin_freeze, origin_pin = frozen, compiled["freeze_sha256"]
        verifier = segments.verify_sourcebound_campaign
        if spec["kind"] in FROZEN_ORIGINS:
            proof_bundle = frozen_bundles[ident]
            need(proof_bundle.manifest_sha256 == spec["freeze_manifest_sha256"], "frozen origin manifest differs")
            origin_freeze, proof = compiler.verify_frozen_precheck(proof_bundle, spec["freeze_sha256"], source, q)
            need(origin_freeze["kernel_fingerprints"] == frozen["kernel_fingerprints"]
                 and origin_freeze["test_methods"] == frozen["test_methods"]
                 and origin_freeze["scope_sha256"] == frozen["scope_sha256"],
                 "new frozen origin changes same-source compiler types or mandatory methods")
            origin_pin = spec["freeze_sha256"]
            verifier = (segments.verify_frozen_terminal_prefix if spec["kind"] == "FROZEN_RUNTIME_TERMINAL_PREFIX"
                        else segments.verify_frozen_campaign)
            frozen_origins[origin_pin] = proof
        packet = verifier(bundle, origin_freeze, origin_pin,
            spec["cleanup_locations"], auditor_path, supervisor_path,
            harness_paths[ident], spec["harness_sha256"], q)
        packets[ident] = packet
        histories[ident] = packet
    hosted = authenticate_hosted(api, selected, policy, q=q)
    reconciliation = reconcile_origins(policy, packets, selected["method_origin_selection"], hosted, compiled, frozen_origins)
    controls = control_dispositions(policy, reconciliation["method_evidence"])
    complete = (reconciliation["method_observation_complete"]
                and reconciliation["complete_frozen_runtime_binding"]
                and all(r["method_references_complete"] for r in controls["rows"]))
    return {"format": FORMAT, "status": "COMPOSITE_SOURCE_OBSERVATIONS_COMPLETE_EXTERNAL_GATES_OUTSTANDING"
            if complete else "COMPOSITE_OBSERVATIONS_INCOMPLETE",
        "receiver_selection_sha256": selection_pin, "source": source, "lane": selected["lane"],
        "compiler_evidence": compiled, "hosted_evidence": hosted, "control_dispositions": controls,
        "verified_frozen_origins": frozen_origins,
        "origin_attempt_history": histories, **reconciliation,
        "full_source_qualification_complete": complete, "original_v2_verdict_preserved": True,
        "original_v2_verdict": original_history["original_v2_verdict"],
        "historical_case_intake_eligible": complete and selected["lane"] == "ACTUAL_MERGED_MAIN",
        "local_complete": False, "release_complete": False, "independent_case_accepted": False,
        "external_gates": original_history["external_gates"],
        "authority": dict(AUTHORITY), **AUTHORITY}


def require_complete_merged(result, source):
    """Guard for the v3 historical consumer, after observe() recomputation."""
    need(result.get("format") == FORMAT and result.get("lane") == "ACTUAL_MERGED_MAIN"
         and result.get("source") == source and result.get("full_source_qualification_complete") is True
         and result.get("historical_case_intake_eligible") is True
         and result.get("method_observation_complete") is True
         and result.get("complete_frozen_runtime_binding") is True
         and result.get("release_complete") is False and result.get("authority") == AUTHORITY
         and result.get("original_v2_verdict_preserved") is True,
         "historical intake requires recomputed complete actual-merged-main composite evidence")
    need(result["hosted_evidence"]["contexts"]["push"] is not None,
         "actual merged source lacks authenticated main-push evidence")
    return result


def receiving_inputs(raw, selected):
    """Filesystem locations carry no authority; all bytes are pinned in selection."""
    config = parse(raw)
    method.fields(config, "local_root source_locations harness_paths frozen_locations auditor_path "
                  "supervisor_path prefix_history_paths", "wrong receiver input locations")
    original = compiler.EvidenceBundle(config["local_root"], selected["local_manifest_sha256"])
    frozen = {}
    need(type(config["frozen_locations"]) is dict, "invalid frozen origin locations")
    for ident, locations in config["frozen_locations"].items():
        method.fields(locations, "root manifest_name", "invalid frozen origin bundle location")
        need(ident in selected["method_sources"], "unselected frozen origin location")
        frozen[ident] = compiler.EvidenceBundle(locations["root"],
            selected["method_sources"][ident]["freeze_manifest_sha256"], locations["manifest_name"])
    return original, config["source_locations"], {"auditor_path": config["auditor_path"],
        "supervisor_path": config["supervisor_path"], "harness_paths": config["harness_paths"],
        "frozen_bundles": frozen, "prefix_history_paths": config["prefix_history_paths"]}


def github_api():
    from verification.research import unified_integration_qualification as q
    token = os.environ.get("GITHUB_TOKEN")
    need(token, "receiver requires read-only GitHub access")
    sys.path.insert(0, str(q.ROOT / "verification/application_successor"))
    sys.path.insert(0, str(q.ROOT / "apps/permansson/application-successor/src"))
    from release_gate import GitHub
    return GitHub(method.REPOSITORY, token)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selection", type=Path, required=True)
    parser.add_argument("--selection-sha256", required=True)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    raw = compiler.read_regular(args.selection, limit=8_000_000)
    selected = select(raw, args.selection_sha256)
    original, sources, options = receiving_inputs(compiler.read_regular(args.inputs, limit=1_000_000), selected)
    result = observe(github_api(), raw, args.selection_sha256, original, sources, **options)
    from verification.research import unified_integration_qualification as q
    output = q.external_output(args.output)
    with output.open("xb") as stream:
        stream.write(canonical(result) + b"\n")
    return 0 if result["full_source_qualification_complete"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
