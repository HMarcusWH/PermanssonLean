"""Receiver-side review of individual historical cases after an actual merge.

The receiver independently pins its source, assignments and local replay hashes.
GitHub authenticates two Research Lean contexts. Those jobs did not produce the
local F2/F5 reports. No output here changes a case, a policy or release status.
"""
from __future__ import annotations

import argparse
from datetime import datetime
import io
import os
from pathlib import Path
import sys
import time
import zipfile

from verification.integrity.ci_context import REPOSITORY
from verification.integrity.reports import strict_json
from verification.research import historical_case_dossier_v2 as h
from verification.research import historical_case_execution_v2 as export
from verification.research import unified_integration_qualification as q
from verification.research.unified_scope_catalog_v2 import control_execution
from verification.research.xcomp.provider_replay import digest_json

DENIALS = {"independent_case_accepted": False, "release_approved": False,
           "mathematical_truth_established": False, "historical_status_changed": False}
WORKFLOW = ".github/workflows/research-lean.yml"
CHECK_URL = "https://api.github.com/repos/" + REPOSITORY + "/check-runs/"


def _bounded(path, limit):
    path = Path(path).absolute()
    h.need(path == path.resolve(strict=True) and path.is_file() and 0 < path.stat().st_size <= limit,
           "regular, bounded evidence file required")
    with path.open("rb") as stream:
        raw = stream.read(limit + 1)
    h.need(0 < len(raw) <= limit, "empty or oversized evidence")
    return raw


def _ids(values):
    return (type(values) is list and 0 < len(values) <= 128 and
            all(type(v) is str and h.IDENTIFIER.fullmatch(v) for v in values) and
            len(values) == len(set(values)))


def selection(raw, pin):
    h.need(h.digest(raw) == pin, "receiver selection digest differs")
    s = h.exact(h.read_json(raw, 262144),
                "format repository pull_request head_sha source_commit source_tree pr_run push_run "
                "source_author_ids assignments qualification_sha256 historical_sha256", "receiver selection")
    h.need(s["format"] == "Permansson.HistoricalReviewSelection.v2" and
           s["repository"] == REPOSITORY and _ids(s["source_author_ids"]), "invalid receiver selection")
    for k in ("pr_run", "push_run"):
        h.exact(s[k], "run_id run_attempt check_run_id", k)
    numbers = [s["pull_request"], *s["pr_run"].values(), *s["push_run"].values()]
    h.need(all(type(i) is int and 0 < i < 2**53 for i in numbers) and
           all(s["pr_run"][k] != s["push_run"][k] for k in ("run_id", "check_run_id")),
           "invalid or conflated PR/push contexts")
    for field in ("source_commit", "head_sha", "source_tree", "qualification_sha256", "historical_sha256"):
        pattern = h.SHA256 if field.endswith("_sha256") else h.SHA40
        h.need(type(s[field]) is str and pattern.fullmatch(s[field]), "invalid " + field)
    assignments = s["assignments"]
    h.need(type(assignments) is dict and set() < assignments.keys() <= h.CASE_KEYS, "unknown or empty case set")
    for roles in assignments.values():
        h.need(type(roles) is dict and set() < roles.keys() <= h.ROLES and
               all(_ids(ids) and set(ids).isdisjoint(s["source_author_ids"]) for ids in roles.values()),
               "empty, duplicate or self-assigned role")
    return s


def _run_context(api, event, ids, sha):
    """Bind a latest successful check to its run, attempt and exact source artifact."""
    rid, attempt, check = (ids[k] for k in ("run_id", "run_attempt", "check_run_id"))
    path = f"/actions/runs/{rid}"
    run = api.json(path)
    h.need(run["id"] == rid and run["run_attempt"] == attempt and run["event"] == event and
           run["head_sha"] == sha and run["path"] == WORKFLOW and
           run["repository"]["full_name"] == REPOSITORY and run["status"] == "completed" and
           run["conclusion"] == "success" and (event != "push" or run["head_branch"] == "main"),
           "run is stale, unsuccessful or outside expected source")
    jobs = api.json(f"{path}/attempts/{attempt}/jobs?per_page=100")
    h.need(jobs["total_count"] == len(jobs["jobs"]) == 1, "unexpected Research Lean job set")
    job = jobs["jobs"][0]
    h.need(job["run_id"] == rid and job["run_attempt"] == attempt and job["name"] == "research" and
           job["head_sha"] == sha and job["status"] == "completed" and job["conclusion"] == "success" and
           job["check_run_url"] == CHECK_URL + str(check), "wrong research check, attempt or source")
    checks = api.json(f"/commits/{sha}/check-runs?check_name=research&filter=latest&per_page=100")
    h.need(checks["total_count"] == len(checks["check_runs"]) <= 100, "truncated check list")
    matching = [c for c in checks["check_runs"] if c["app"]["slug"] == "github-actions"
                and c["name"] == "research" and c["head_sha"] == sha]
    h.need(len(matching) == 1 and matching[0]["id"] == check and matching[0]["status"] == "completed"
           and matching[0]["conclusion"] == "success", "missing, stale or ambiguous research check")
    listing = api.json(path + "/artifacts?per_page=100")
    h.need(listing["total_count"] == len(listing["artifacts"]) <= 100, "truncated artifact list")
    entries = [a for a in listing["artifacts"] if a["name"] == "legacy-research-source-context"]
    h.need(len(entries) == 1, "source context absent or ambiguous")
    a = entries[0]
    stamp = datetime.fromisoformat
    h.need(a["expired"] is False and a["workflow_run"]["id"] == rid and
           a["workflow_run"]["head_sha"] == sha and 0 < a["size_in_bytes"] <= 131072 and
           stamp(job["started_at"]) <= stamp(a["created_at"]) <= stamp(job["completed_at"]),
           "source artifact outside producing job")
    raw = api.bytes(f"/actions/artifacts/{a['id']}/zip")
    h.need(len(raw) == a["size_in_bytes"] and a["digest"] == "sha256:" + h.digest(raw),
           "source context archive changed")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        h.need(z.namelist() == ["required-source.json"] and z.infolist()[0].file_size <= 65536,
               "invalid source context artifact")
        ctx = h.read_json(z.read("required-source.json"), 65536)
    h.need(ctx["format"] == "Permansson.Hardening.CIContext.v1" and ctx["repository"] == REPOSITORY
           and ctx["event"] == event and ctx["run_id"] == rid and ctx["run_attempt"] == attempt
           and h.SHA40.fullmatch(ctx["checked_sha"]) and h.SHA256.fullmatch(ctx["event_sha256"]),
           "artifact event identity differs")
    return {"context": ctx, "check_run_id": check, "job_id": job["id"],
            "artifact_id": a["id"], "archive_sha256": h.digest(raw)}


def provenance(api, s):
    pr = api.json("/pulls/" + str(s["pull_request"]))
    h.need(pr["number"] == s["pull_request"] and pr["merged"] is True and
           pr["base"]["repo"]["full_name"] == REPOSITORY and pr["base"]["ref"] == "main" and
           pr["head"]["sha"] == s["head_sha"] and pr["merge_commit_sha"] == s["source_commit"] and
           pr["user"]["login"].lower() in s["source_author_ids"],
           "wrong PR, target, author, head or merge")
    before = _run_context(api, "pull_request", s["pr_run"], s["head_sha"])
    after = _run_context(api, "push", s["push_run"], s["source_commit"])
    left, right = before["context"], after["context"]
    h.need(left["pr_number"] == s["pull_request"] and left["head_sha"] == s["head_sha"] and
           right["checked_sha"] == s["source_commit"] and right["pr_number"] is None and
           left["checked_tree"] == right["checked_tree"] == s["source_tree"],
           "PR and push context disagreement")
    for ctx in (left, right):
        obj = api.json("/git/commits/" + ctx["checked_sha"])
        h.need(obj["sha"] == ctx["checked_sha"] and obj["tree"]["sha"] == s["source_tree"] and
               [p["sha"] for p in obj["parents"]] == [left["base_sha"], s["head_sha"]],
               "expected matching ordered synthetic and real merge parents")
    return {"pull_request": before, "push": after}


# The historical display probe includes 14 definitions and 6 structures.
# Lean's separate .thmInfo inventory cannot emit these 20 declarations.
DISPLAY_ONLY = frozenset("PermanssonResearch." + name for name in (
    "GrammarRobust.RowPatch.Compatible", "MultiAgent.mediatedAction",
    "MultiAgent.withMediatedActions", "MultiAgent.PlayerSwap.generator",
    "MultipleLimit.StationaryConditional.conditionalKernel",
    "Perturbation.FirstMomentInvariant.generatedPerturbation",
    "Quotient.DiscountedCanonicalWitnessExamples.SourceBoundExactWitness.exactKernelPointWitness",
    "Quotient.projectedCommonKernel", "ReverseSolver.AdaptiveGrammarControl.CertifiedMenu",
    "ReverseSolver.FiniteMonitor.BehavioralPolicy", "ReverseSolver.InfiniteSafety.pathLaw",
    "ReverseSolver.Belief.ObservationPolicy", "ReverseSolver.C11.referenceWeights",
    "ReverseSolver.FiniteMonitor.realizedPolicy",
    "ReverseSolver.NonlinearPeriodThree.booleanClassFunctional",
    "ReverseSolver.RectangularFiniteGame.Controller", "ReverseSolver.RectangularFiniteGame.Nature",
    "ReverseSolver.RectangularFiniteGame.gameMass",
    "ReverseSolver.StationaryOccupation.computedStationaryPolicy",
    "ReverseSolver.StationaryOccupation.ExactClassFunctional",
))


def _qualification(read, run, source):
    policy_raw = (q.AREA / "qualification_scope.v2.json").read_bytes()
    policy = h.read_json(policy_raw)
    h.need(all(type(run.get(k)) is str and h.SHA256.fullmatch(run[k])
               for k in ("freeze_sha256", "control_execution_sha256")), "missing qualification digests")
    # The receiver checks detached bytes. Rechecking today's local compiler
    # would substitute a different environment for the one that produced them.
    frozen = strict_json(read("freeze/freeze.json", run["freeze_sha256"], 128_000_000))
    q.verify_freeze(frozen, check_source=False)
    modules = policy["new_theorem_modules"]
    h.need(frozen["source"] == source and frozen["scope_sha256"] == h.digest(policy_raw)
           and frozen["new_theorem_modules"] == modules and frozen["import_trust_level"] == 1
           and frozen["compiled_closure_sha256"] == h.digest(q.canonical(frozen["compiled_closure"])),
           "frozen source, scope or closure differs")
    results = run["observations"]
    for name in (*q.TARGETS, *q.AREAS):
        obs = results[name]
        h.need(type(obs.get("exit_code")) is int and obs["exit_code"] == 0,
               "missing successful execution: " + name)
        read(f"run/{name}.log", obs["log_sha256"], 128_000_000)
    kernel = results["kernel_types"]
    h.need(type(kernel.get("declarations")) is int and kernel["declarations"] > 0
           and kernel.get("import_trust_level") == 1, "missing kernel execution")
    rows = h.read_json(read("run/kernel_records.json", kernel["records_sha256"], 128_000_000), 128_000_000)
    h.need(q.observed_kernel(modules, rows) == kernel["fingerprints"] == frozen["kernel_fingerprints"]
           and len(rows) == kernel["declarations"]
           and kernel["compiled_closure_sha256"] == frozen["compiled_closure_sha256"]
           and set(kernel["fresh_source_compilations"]) == set(modules),
           "kernel execution differs from freeze")
    for module in modules:
        build = kernel["fresh_source_compilations"][module]
        obj = frozen["compiled_closure"][module]
        h.need(build["exit_code"] == 0 and obj["root"] == "fresh"
               and build["object_sha256"] == obj["files"][".olean"]
               and build["source_sha256"] == q.digest(q.ROOT / (module.replace(".", "/") + ".lean")),
               "kernel source or object differs: " + module)
    records = {}
    for area in q.AREAS:
        methods = results[area]
        q.exact_methods(policy["test_methods"][area], frozen["test_methods"][area])
        raw = read(f"run/{area}.execution.json", methods["record_sha256"])
        records[area] = h.read_json(raw, 32_000_000)
        q.observed_methods(frozen["test_methods"][area], records[area])
        h.need(methods["method_count"] == len(records[area]["outcomes"]), "method count differs")
    expected = control_execution(source, policy, records)
    expected["execution_sha256"] = {a: results[a]["record_sha256"] for a in q.AREAS}
    expected["freeze_sha256"] = run["freeze_sha256"]
    h.need(read("run/control_execution.v2.json", run["control_execution_sha256"]) ==
           q.canonical(expected) + b"\n", "control evidence differs from selected method observations")
    return records["research"]


def evidence(root, s, dossier):
    """Reconcile receiver-pinned local replay bytes, including both compiler logs."""
    hashes = {}

    def read(name, pin, limit=64_000_000):
        raw = _bounded(root / name, limit)
        hashes[name] = h.digest(raw)
        h.need(hashes[name] == pin, "evidence bytes differ: " + name)
        return raw

    # Timings in execution reports are floating point. Statements and policies
    # always use h.read_json, which rejects floating point numbers.
    source = {"commit": s["source_commit"], "tree": s["source_tree"]}
    run = strict_json(read("run/qualification.json", s["qualification_sha256"]))
    hist = strict_json(read("hist/report.json", s["historical_sha256"], 128_000_000))
    h.need(run["source"] == hist["source"] == source and run["phase"] == "all" and
           run["format"] == q.REPORT and run["local_complete"] is True and
           run["release_complete"] is False and run["authority"] == q.AUTHORITY and
           q.completion(run["observations"], run["external_gates"])["local_complete"],
           "matching, complete source execution required")
    record = _qualification(read, run, source)
    targets = export._targets(dossier)
    profile = h.read_json((q.ROOT / "research/post_v201/compatibility/toolchain_matrix.v1.json").read_bytes())
    compiler = profile["profiles"]["opica"]["linux_x86_64_binaries"]["bin/lean"]
    h.need(hist["format"] == "Permansson.HistoricalCaseExecution.v2" and
           hist["status"] == "LOCAL_KERNEL_EXPORT_OBSERVED_REVIEW_REQUIRED" and
           hist["local_kernel_execution_observed"] is True and hist["compiler_sha256"] == compiler and
           hist["dossier_sha256"] == h.object_digest(dossier) and hist["case_count"] == 56 and
           hist["required_declarations"] == len(targets) == 259 and
           hist["owning_modules"] == sorted({m for m, _ in targets}) and
           [o["phase"] for o in hist["observations"]] == ["discovery", "observed"],
           "historical export incomplete or wrong compiler, dossier or probe sequence")
    h.need(read("hist/HistoricalTypes.lean", hist["probe_sha256"]) == export.probe(dossier).encode(),
           "historical probe differs from exact target")
    declarations = h.read_json(read("hist/declarations.json", hist["declarations_sha256"]), 64_000_000)
    closure = h.read_json(read("hist/compiled_closure.json", hist["compiled_closure_sha256"]), 64_000_000)
    prior = None
    for obs in hist["observations"]:
        h.need(obs["command"]["exit_code"] == 0 and obs["command"]["log_sha256"] == obs["log_sha256"]
               and obs["compiled_closure_sha256"] == digest_json(closure), "export command or closure mismatch")
        log = read("hist/" + obs["phase"] + ".log", obs["log_sha256"], 20_000_000)
        parsed, names = export.parse_observation(log, dossier)
        h.need(parsed == declarations and set(names) == set(closure) and (prior is None or prior == names),
               "compiled displays or imported modules differ")
        prior = names
    compiled = hist["fresh_compilation"]
    rows = compiled["records"]
    h.need(q.observed_kernel(hist["owning_modules"], rows) == compiled["fingerprints"],
           "incomplete historical kernel inventory")
    expected = {(m, n) for m, n in targets if n not in DISPLAY_ONLY}
    h.need(len(expected) == 239 and expected <= {(r["module"], r["theorem"]) for r in rows},
           "missing historical theorem target")
    export._bind_compilation(targets, compiled, closure, declarations)
    return {"hashes": hashes, "compiler_sha256": compiler, "outcomes": record["outcomes"],
            "displays": {(r["source"], r["declaration"]): r for r in declarations["declarations"]}}


def packet(s, selection_pin, contexts, evidence_set, row):
    key = row["case_key"]
    subject = {
        "format": "Permansson.HistoricalReviewSubject.v2", "case": row,
        "selection_sha256": selection_pin, "required_reviewers": s["assignments"][key],
        "hosted_research_checks": contexts, "receiver_replay_sha256": evidence_set["hashes"],
        "compiler_sha256": evidence_set["compiler_sha256"],
        "declarations": [evidence_set["displays"][r["source"], r["declaration"]]
                         for r in row["historical_required_declarations"]],
        "method_outcomes": {c["test_id"]: evidence_set["outcomes"][c["test_id"].removeprefix("verification.research.")]
                            for c in row["control_candidates"]},
        "exclusions": ["Local replay evidence has receiver-pinned provenance only.",
                       "Control relevance, objections and the exact literal type require independent review.",
                       "No automatic historical, scholarly, empirical or release decision."],
    }
    scope = {k: s[k] for k in ("repository", "pull_request", "source_commit", "source_tree")}
    scope.update(s["push_run"], case_key=key, criterion_sha256=h.object_digest(row["criterion"]),
                 evidence_subject_sha256=h.object_digest(subject))
    h.need(scope["criterion_sha256"] == row["criterion_sha256"], "criterion digest mismatch")
    return {"scope": h._scope(scope), "subject": subject, **DENIALS}


def assess(packets, s, envelopes, *, policy_raw, policy_pin, now):
    """Every assigned slot requires its own current decision. Any invalid submission blocks."""
    h.need(h.digest(policy_raw) == policy_pin, "untrusted policy bytes")
    policy = h.read_json(policy_raw, 262144)
    h.need(packets and set(packets) == set(s["assignments"]), "omitted or unexpected case packet")
    slots = {(case, role, who): None for case, roles in s["assignments"].items()
             for role, people in roles.items() for who in people}
    h.need(len(envelopes) <= 4096 and 0 < len(slots) <= 4096, "invalid review set")
    invalid, ids, owners = [], set(), {}
    for case, item in packets.items():
        scope, subject = item["scope"], item["subject"]
        expected = {k: s[k] for k in ("repository", "pull_request", "source_commit", "source_tree")}
        expected.update(s["push_run"])
        h.need(all(scope[k] == v for k, v in expected.items()) and
               scope["case_key"] == case == subject["case"]["case_key"] and
               subject["required_reviewers"] == s["assignments"][case] and
               scope["criterion_sha256"] == subject["case"]["criterion_sha256"] ==
               h.object_digest(subject["case"]["criterion"]) and
               scope["evidence_subject_sha256"] == h.object_digest(subject), "packet subject differs")
    for raw in envelopes:
        try:
            statement = h.read_json(raw, 65536)["statement"]
            case = statement["scope"]["case_key"]
            result = h.verify_detached_review(
                raw, policy_bytes=policy_raw, expected_policy_sha256=policy_pin,
                expected_scope=packets[case]["scope"], source_author_ids=s["source_author_ids"], now=now)
            who = result["reviewer_id"]
            slot = (case, result["role"], who)
            h.need(slot in slots, "reviewer or role outside the assignment")
            if slots[slot] is not None:
                conflict = slots[slot]["decision"] != result["decision"]
                invalid.append({"envelope_sha256": h.digest(raw), "additional_decision": result,
                                "reason": "conflicting decisions" if conflict else "duplicate submission"})
                continue
            h.need(result["review_id"] not in ids, "duplicate review ID")
            key = policy["keys"][statement["key_id"]]["public_key"]
            h.need(owners.setdefault(key, who) == who, "same signing key assigned to different identities")
            slots[slot] = {**result, "envelope_sha256": h.digest(raw)}
            ids.add(result["review_id"])
        except (ValueError, TypeError, KeyError, AttributeError) as exc:
            reason = str(exc) if isinstance(exc, h.DossierError) else "malformed or out-of-scope review"
            invalid.append({"envelope_sha256": h.digest(raw), "reason": reason})
    # A submitted subset cannot hide a current dissenting reviewer by
    # dropping the reviewer from the assignment but keeping the policy.
    latest = policy.get("latest_review_ids")
    h.need(type(latest) is dict and len(latest) <= 4096, "invalid latest-review map")
    for key in latest:
        parts = key.split("|")
        h.need(len(parts) == 3, "invalid latest-review slot")
        who, case, role = parts
        if case in packets and (case, role, who) not in slots:
            invalid.append({"slot": key, "reason": "current decision omitted from receiver assignment"})
    cases = {}
    for case in sorted(packets):
        assigned = [dict(reviewer_id=who, role=role, result=result)
                    for (name, role, who), result in sorted(slots.items()) if name == case]
        decisions = {row["result"]["decision"] if row["result"] else "MISSING" for row in assigned}
        complete = not invalid and decisions == {"APPROVED"}
        cases[case] = {"scope": packets[case]["scope"], "assignments": assigned,
                       "dispositions": sorted(decisions), "all_assigned_roles_approved": complete,
                       "status": "OWNER_DECISION_REQUIRED" if complete else "BLOCKED", **DENIALS}
    return {"format": "Permansson.HistoricalReviewIntake.v2", "evaluated_at": now,
            "policy_sha256": policy_pin, "invalid_submissions": invalid, "cases": cases,
            "all_assigned_roles_approved": all(c["all_assigned_roles_approved"] for c in cases.values()),
            **DENIALS}


def prepare(api, s, selection_pin, root):
    source = (s["source_commit"], s["source_tree"])
    q.clean_source(q.ROOT, *source)
    dossier = h.build_dossier()
    h.need(h.read_json((h.ROOT / h.CROSSWALK).read_bytes()) == dossier, "stale case crosswalk")
    observations = evidence(root, s, dossier)
    contexts = provenance(api, s)
    result = {row["case_key"]: packet(s, selection_pin, contexts, observations, row)
              for row in dossier["cases"] if row["case_key"] in s["assignments"]}
    q.clean_source(q.ROOT, *source)
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["prepare", "assess"])
    for name in ("selection", "evidence", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--selection-sha256", required=True)
    parser.add_argument("--policy", type=Path)
    parser.add_argument("--policy-sha256")
    parser.add_argument("--envelope", type=Path, action="append", default=[])
    args = parser.parse_args(argv)
    if args.mode == "prepare" and (args.policy or args.policy_sha256 or args.envelope):
        parser.error("prepare does not ingest reviews")
    if args.mode == "assess" and not (args.policy and args.policy_sha256):
        parser.error("assess requires receiver policy and its independent digest")
    destination = q.external_output(args.output)
    selected = selection(_bounded(args.selection, 262144), args.selection_sha256)
    token = os.environ.get("GITHUB_TOKEN")
    h.need(token, "receiver requires read-only GitHub access")
    sys.path.insert(0, str(q.ROOT / "verification/application_successor"))
    sys.path.insert(0, str(q.ROOT / "apps/permansson/application-successor/src"))
    from release_gate import GitHub
    packets = prepare(GitHub(REPOSITORY, token), selected, args.selection_sha256, args.evidence)
    result = {"format": "Permansson.HistoricalReviewPackets.v2", "packets": packets, **DENIALS}
    if args.mode == "assess":
        h.need(len(args.envelope) <= 4096, "too many review files")
        result = assess(packets, selected, [_bounded(path, 65536) for path in args.envelope],
                        policy_raw=_bounded(args.policy, 262144), policy_pin=args.policy_sha256,
                        now=int(time.time()))
    with destination.open("xb") as handle:
        handle.write(q.canonical(result) + b"\n")
    return 0 if args.mode == "prepare" or result["all_assigned_roles_approved"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
