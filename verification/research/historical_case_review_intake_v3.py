"""Historical review intake requiring recomputed complete composite v3 evidence.

This separate entry never accepts a PR-head diagnostic, a mutable PASS summary,
or a forged original v2 success.  It reuses the established export/type/axiom
and detached-review verifiers.  No case or release status is changed.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import time

try:
    from . import unified_composite_qualification_v3 as composite
except ImportError:
    import unified_composite_qualification_v3 as composite


def selection(raw, pin):
    from verification.research import historical_case_dossier_v2 as h
    from verification.research import historical_case_review_intake_v2 as old
    need = composite.need
    need(composite.digest(raw) == pin, "receiver historical selection digest differs")
    selected = h.read_json(raw, 262144)
    h.exact(selected, "format repository pull_request head_sha source_commit source_tree pr_run push_run "
            "source_author_ids assignments composite_selection_sha256 composite_sha256 historical_sha256",
            "versioned historical receiver selection")
    need(selected["format"] == "Permansson.HistoricalReviewSelection.v3"
         and selected["repository"] == composite.method.REPOSITORY
         and old._ids(selected["source_author_ids"]), "invalid historical selection")
    for key in ("pr_run", "push_run"):
        h.exact(selected[key], "run_id run_attempt check_run_id", key)
    values = [selected["pull_request"], *selected["pr_run"].values(), *selected["push_run"].values()]
    need(all(type(v) is int and 0 < v < 2**53 for v in values)
         and all(selected["pr_run"][k] != selected["push_run"][k] for k in ("run_id", "check_run_id")),
         "invalid or conflated PR/push checks")
    for key in ("head_sha", "source_commit", "source_tree", "composite_selection_sha256",
                "composite_sha256", "historical_sha256"):
        pattern = composite.compiler.SHA if key.endswith("_sha256") else composite.compiler.OID
        need(composite.compiler.valid(selected[key], pattern), "invalid historical source/evidence digest")
    assignments = selected["assignments"]
    need(type(assignments) is dict and set() < assignments.keys() <= h.CASE_KEYS,
         "unknown or empty case assignments")
    for roles in assignments.values():
        need(type(roles) is dict and set() < roles.keys() <= h.ROLES
             and all(old._ids(ids) and set(ids).isdisjoint(selected["source_author_ids"])
                     for ids in roles.values()), "invalid, repeated or self-assigned review role")
    return selected


def historical_export(bundle, selected, dossier, verified_composite):
    """Established v2 export predicates, without its impossible all-local gate.

    Caller must supply the result freshly recomputed by receive(), never parse
    an asserted complete summary and pass it here as an authentication step.
    """
    from verification.research import historical_case_dossier_v2 as h
    from verification.research import historical_case_execution_v2 as export
    from verification.research import historical_case_review_intake_v2 as old
    from verification.research import unified_integration_qualification as q
    from verification.research.xcomp.provider_replay import digest_json
    need = composite.need
    source = {"commit": selected["source_commit"], "tree": selected["source_tree"]}
    composite.require_complete_merged(verified_composite, source)
    hist = bundle.json("hist/report.json", selected["historical_sha256"])
    targets = export._targets(dossier)
    profile = h.read_json((q.ROOT / "research/post_v201/compatibility/toolchain_matrix.v1.json").read_bytes())
    compiler = profile["profiles"]["opica"]["linux_x86_64_binaries"]["bin/lean"]
    need(hist["source"] == source and hist["format"] == "Permansson.HistoricalCaseExecution.v2"
         and hist["status"] == "LOCAL_KERNEL_EXPORT_OBSERVED_REVIEW_REQUIRED"
         and hist["local_kernel_execution_observed"] is True and hist["compiler_sha256"] == compiler
         and hist["dossier_sha256"] == h.object_digest(dossier)
         and type(hist["case_count"]) is int and hist["case_count"] == 56
         and hist["required_declarations"] == len(targets) == 259
         and hist["owning_modules"] == sorted({m for m, _ in targets})
         and [o["phase"] for o in hist["observations"]] == ["discovery", "observed"],
         "historical export lacks exact source, compiler, dossier or probe sequence")
    need(bundle.read("hist/HistoricalTypes.lean", hist["probe_sha256"]) == export.probe(dossier).encode(),
         "historical probe differs from exact target")
    declarations = h.read_json(bundle.read("hist/declarations.json", hist["declarations_sha256"]), 64_000_000)
    closure = h.read_json(bundle.read("hist/compiled_closure.json", hist["compiled_closure_sha256"]), 64_000_000)
    prior = None
    for observation in hist["observations"]:
        need(type(observation["command"]["exit_code"]) is int and observation["command"]["exit_code"] == 0
             and observation["command"]["log_sha256"] == observation["log_sha256"]
             and observation["compiled_closure_sha256"] == digest_json(closure), "historical export command/closure differs")
        log = bundle.read("hist/" + observation["phase"] + ".log", observation["log_sha256"], 20_000_000)
        parsed, names = export.parse_observation(log, dossier)
        need(parsed == declarations and set(names) == set(closure) and (prior is None or prior == names),
             "historical compiled displays or imported modules differ")
        prior = names
    compiled = hist["fresh_compilation"]
    rows = compiled["records"]
    need(q.observed_kernel(hist["owning_modules"], rows) == compiled["fingerprints"],
         "incomplete historical kernel declaration inventory")
    expected = {(m, n) for m, n in targets if n not in old.DISPLAY_ONLY}
    need(len(expected) == 239 and expected <= {(r["module"], r["theorem"]) for r in rows},
         "historical theorem target missing")
    export._bind_compilation(targets, compiled, closure, declarations)
    return {"hashes": dict(bundle.read_pins), "compiler_sha256": compiler,
        "outcomes": {m: r["local_outcome"] for m, r in verified_composite["method_evidence"]["research"].items()},
        "method_origins": verified_composite["method_evidence"]["research"],
        "composite_sha256": selected["composite_sha256"],
        "displays": {(r["source"], r["declaration"]): r for r in declarations["declarations"]}}


def receive(api, selected, composite_selection_raw, local_bundle, source_locations,
            historical_bundle, dossier, *, auditor_path, supervisor_path, harness_paths,
            frozen_bundles=None, prefix_history_paths=None):
    """Re-authenticate hosted events and every local origin before historical intake."""
    bound = composite.select(composite_selection_raw, selected["composite_selection_sha256"])
    composite.need(bound["lane"] == "ACTUAL_MERGED_MAIN"
        and all(bound[k] == selected[k] for k in
            ("repository", "pull_request", "head_sha", "source_commit", "source_tree",
             "pr_run", "push_run", "source_author_ids")), "historical and composite source selections disagree")
    result = composite.observe(api, composite_selection_raw, selected["composite_selection_sha256"],
        local_bundle, source_locations, auditor_path=auditor_path,
        supervisor_path=supervisor_path, harness_paths=harness_paths, frozen_bundles=frozen_bundles,
        prefix_history_paths=prefix_history_paths)
    composite.need(composite.digest(composite.canonical(result)) == selected["composite_sha256"],
                   "recomputed composite differs from receiver-selected complete contract")
    evidence = historical_export(historical_bundle, selected, dossier, result)
    return result, evidence


def packet(selected, selection_pin, contexts, evidence, row):
    from verification.research import historical_case_review_intake_v2 as old
    from verification.research import historical_case_dossier_v2 as h
    result = old.packet(selected, selection_pin, contexts, evidence, row)
    subject = result["subject"]
    subject["format"] = "Permansson.HistoricalReviewSubject.v3"
    subject["composite_sha256"] = evidence["composite_sha256"]
    subject["method_origins"] = {key: evidence["method_origins"][key.removeprefix("verification.research.")]
                                 for key in subject["method_outcomes"]}
    result["scope"]["evidence_subject_sha256"] = h.object_digest(subject)
    return result


def assess(packets, selected, envelopes, *, policy_raw, policy_pin, now):
    from verification.research import historical_case_review_intake_v2 as old
    composite.need(all(p["subject"].get("format") == "Permansson.HistoricalReviewSubject.v3"
                       and p["subject"].get("composite_sha256") == selected["composite_sha256"]
                       for p in packets.values()), "historical packets lack versioned complete contract")
    result = old.assess(packets, selected, envelopes, policy_raw=policy_raw, policy_pin=policy_pin, now=now)
    result["format"] = "Permansson.HistoricalReviewIntake.v3"
    result["composite_sha256"] = selected["composite_sha256"]
    return result


def prepare(api, selected, selection_pin, composite_raw, original, sources, historical, **options):
    from verification.research import historical_case_dossier_v2 as h
    from verification.research import unified_integration_qualification as q
    q.clean_source(q.ROOT, selected["source_commit"], selected["source_tree"])
    dossier = h.build_dossier()
    composite.need(h.read_json((h.ROOT / h.CROSSWALK).read_bytes()) == dossier, "stale historical case crosswalk")
    verified, observations = receive(api, selected, composite_raw, original, sources, historical, dossier, **options)
    contexts = verified["hosted_evidence"]["contexts"]
    result = {row["case_key"]: packet(selected, selection_pin, contexts, observations, row)
              for row in dossier["cases"] if row["case_key"] in selected["assignments"]}
    q.clean_source(q.ROOT, selected["source_commit"], selected["source_tree"])
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("prepare", "assess"))
    for name in ("selection", "composite-selection", "inputs", "historical-root", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--selection-sha256", required=True)
    parser.add_argument("--historical-manifest-sha256", required=True)
    parser.add_argument("--policy", type=Path)
    parser.add_argument("--policy-sha256")
    parser.add_argument("--envelope", type=Path, action="append", default=[])
    args = parser.parse_args(argv)
    if args.mode == "prepare" and (args.policy or args.policy_sha256 or args.envelope):
        parser.error("prepare does not ingest reviews")
    if args.mode == "assess" and not (args.policy and args.policy_sha256):
        parser.error("assess requires receiver policy and its independent digest")
    selected = selection(composite.compiler.read_regular(args.selection, limit=262144), args.selection_sha256)
    raw = composite.compiler.read_regular(args.composite_selection, limit=8_000_000)
    bound = composite.select(raw, selected["composite_selection_sha256"])
    original, sources, options = composite.receiving_inputs(
        composite.compiler.read_regular(args.inputs, limit=1_000_000), bound)
    historical = composite.compiler.EvidenceBundle(args.historical_root, args.historical_manifest_sha256)
    packets = prepare(composite.github_api(), selected, args.selection_sha256, raw, original, sources, historical, **options)
    from verification.research import historical_case_review_intake_v2 as old
    result = {"format": "Permansson.HistoricalReviewPackets.v3", "packets": packets, **old.DENIALS}
    if args.mode == "assess":
        composite.need(len(args.envelope) <= 4096, "too many review envelopes")
        result = assess(packets, selected, [composite.compiler.read_regular(p, limit=65536) for p in args.envelope],
            policy_raw=composite.compiler.read_regular(args.policy, limit=262144),
            policy_pin=args.policy_sha256, now=int(time.time()))
    from verification.research import unified_integration_qualification as q
    output = q.external_output(args.output)
    with output.open("xb") as stream:
        stream.write(composite.canonical(result) + b"\n")
    return 0 if args.mode == "prepare" or result["all_assigned_roles_approved"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
