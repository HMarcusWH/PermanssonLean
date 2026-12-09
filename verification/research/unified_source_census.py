"""I00 recovery: validate source identity and scope, never infer proof acceptance.

The immutable Library text views and remote baseline inventory are bound by
Git blob identity. The actual checkout is verified by the existing GitRepo
canonical object reader; this module does not replace the historical runners.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
SCOPE = "research/post_v201/unified_integration/"
BASE = "5d15113348be61000e2bf764a3eaf1fd88c10099"
TREE = "b497c01599a45013812a6135de582a48da37556f"
PARENTS = ("1c082cc9b96daa8f4746fa7cc98efe3bc76af961",
           "16520b198626422274e3dd8408d83b413c34e48d")
PINNED = {
    "baseline.v2.json": "35c1ba2b9e350fa13c26181a7fc866badffd18b3",
    "plan.v2.library.md": "1c40ae374f0a83c684348b720ed0847cbdcf8ee4",
    "workorders.v2.library.json": "3245d48d80870558483fce4e166efc933dfea3a1",
    "obligation_crosswalk.v2.json": "442256d4a99d4654a44a3eac70e73b4c2419779f",
    "RECOVERY.md": "25450439bb088bbf4880b9ce333784593047d4d8",
}
MODIFIABLE = frozenset((
    "PermanssonResearch.lean",
    "apps/permansson/application-successor/IMPLEMENTATION_MANIFEST.json",
    "apps/permansson/application-successor/docs/README.md",
    "apps/permansson/application-successor/docs/GENERALIZED_DYNAMICS_CANDIDATE.md",
    "docs/operations/README.md",
    "research/post_v201/compatibility/README.md",
))
PROTECTED = (".github/", "PermanssonLean/", "application/", "release/",
             "archival/", "paper/", "paper2/v2.0.1/")
ADD_PREFIXES = ("PermanssonResearch/", "apps/permansson/application-successor/",
                "docs/", "research/", "verification/research/",
                "paper2/next-edition-candidate/", "paper2/addenda/")
HISTORICAL = {
    154: (PARENTS[0], "551c1df8a22aa605aab3badfc85f06742ed1a854",
          "verification/research/next_integration_qualification.py"),
    155: (BASE, TREE, "verification/research/successor_release_candidate.py"),
}
RUNS = {"Lean": 48321219399, "Integrity portability": 48321219255,
        "Executable verification": 48321219461, "Research integrity": 48321219414,
        "Application contract": 48321219275, "Research Lean": 48321219453}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def full_oid(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value),
            "expected complete lowercase Git object identity")
    return value


def path_ok(path):
    return (isinstance(path, str) and path and "\\" not in path and
            len(path) <= 1024 and all(32 <= ord(c) != 127 and not 0xD800 <= ord(c) <= 0xDFFF for c in path) and
            not path.startswith("/") and
            all(p not in ("", ".", "..", ".git") for p in path.split("/")))


def inventory(rows):
    """Convert ordered path/mode/type/OID rows to an exact map, rejecting aliases."""
    result = {}
    for row in rows:
        require(isinstance(row, (tuple, list)) and len(row) == 4, "bad inventory row")
        path, mode, kind, oid = row
        require(path_ok(path) and path not in result, "unsafe or duplicate inventory path")
        require(kind == "blob" and mode in ("100644", "100755"), "unsupported source entry")
        result[path] = (mode, kind, full_oid(oid))
    return result


def git_inventory(repo, head):
    return inventory((p.decode("utf-8", "strict"), e.mode, e.object_type, e.oid)
                     for p, e in repo.tree(full_oid(head)).items())


def verify_identity(commit, head, tree, parents=None):
    require(commit.oid == full_oid(head) and commit.tree == full_oid(tree), "source identity differs")
    if parents is not None:
        require(tuple(commit.parents) == tuple(parents), "ordered commit parents differ")


def compare_delta(before, after):
    """No deletions or changes to existing providers outside the frozen edit scope."""
    require(before.keys() <= after.keys(), "baseline source deletion")
    changes = []
    for path in sorted(after):
        old, new = before.get(path), after[path]
        if old == new:
            continue
        require(not path.startswith(PROTECTED), "protected source changed: " + path)
        if old is None:
            require(path.startswith(ADD_PREFIXES) and new[:2] == ("100644", "blob"),
                    "unsupported additive path or mode: " + path)
            status = "A"
        else:
            require(path in MODIFIABLE and old[:2] == new[:2], "unapproved existing-source change: " + path)
            status = "M"
        changes.append({"path": path, "status": status, "before": old, "after": new})
    return changes


def verify_research_append(old, new, after):
    if old == new:
        return
    require(old.endswith(b"\n") and new.startswith(old), "research root is not append-only")
    modules = new[len(old):].decode("utf-8", "strict").splitlines()
    seen = set(old.decode("utf-8", "strict").splitlines())
    require(any(line.strip() for line in modules), "missing appended research import")
    for line in modules:
        if not line.strip():
            continue
        require(re.fullmatch(r"import PermanssonResearch(?:\.[A-Za-z0-9_]+)+", line) and line not in seen,
                "invalid appended research import")
        seen.add(line)
        require(line[7:].replace(".", "/") + ".lean" in after, "appended module is absent")


def historical_runner(pr, head, tree):
    require(type(pr) is int and pr in HISTORICAL, "unknown historical replay")
    anchor, anchor_tree, runner = HISTORICAL[pr]
    require((head, tree) == (anchor, anchor_tree), "historical replay requires its exact anchor")
    return runner


def verify_main_observations(rows):
    require(isinstance(rows, list) and len(rows) == len(RUNS), "incomplete observed workflow set")
    found = {}
    for r in rows:
        name = r.get("name")
        require(name in RUNS and name not in found and type(r.get("id")) is int and r["id"] == RUNS[name],
                "wrong or duplicate observed workflow")
        require(r.get("head_sha") == BASE and r.get("head_branch") == "main" and r.get("event") == "push"
                and r.get("status") == "completed" and r.get("conclusion") == "success"
                and type(r.get("run_attempt")) is int and r["run_attempt"] == 1,
                "stale or unsuccessful workflow observation")
        found[name] = r["id"]
    return {"status": "REMOTE_OBSERVATION_ONLY", "workflow_ids": found,
            "authenticated_ci_receipt": False, "independent_acceptance": False}


def require_test_identities(expected, observed):
    require(expected and len(expected) == len(set(expected)) and
            len(observed) == len(set(observed)) and set(expected) == set(observed),
            "mandatory test identities differ")


def plan_projection(p):
    return dict(id=p["id"], master_workorders=p["master_workorders"], depends_on=p["depends_on"],
                proposed_paths=p["proposed_paths"], mandatory_discriminators=[d["id"] for d in p["mandatory_discriminators"]],
                prior_provider_paths=p["existing_provider_routes"])


def verify_plan(plan, crosswalk, ledger):
    require(plan["baseline"]["commit"] == BASE and plan["baseline"]["tree"] == TREE, "wrong planning baseline")
    packages = plan["work_packages"]
    ids = [f"I{i:02}" for i in range(31)]
    require([p["id"] for p in packages] == ids, "package inventory differs")
    seen, paths, controls = set(), [], []
    for p in packages:
        require(len(p["depends_on"]) == len(set(p["depends_on"])) and set(p["depends_on"]) <= seen,
                "invalid dependency graph")
        seen.add(p["id"])
        require(p["optional_research"] is (int(p["id"][1:]) >= 28), "research gate differs")
        require(p["optional_research"] or all(int(d[1:]) < 28 for d in p["depends_on"]), "mandatory depends on optional")
        paths += p["proposed_paths"]
        controls += [d["id"] for d in p["mandatory_discriminators"]]
    require(len(paths) == len(set(paths)) == 159 and all(path_ok(p) for p in paths), "planned path inventory differs")
    require(len(controls) == len(set(controls)) == 186, "planned control inventory differs")
    require(len(plan["xcomp_original_work_orders"]) == 13 and len(plan["n00_n17_original_work_orders"]) == 18
            and len(plan["xcomp_original_qualification_slices"]) == 10, "inherited inventory differs")
    require(crosswalk["packages"] == [plan_projection(p) for p in packages], "package crosswalk differs")
    for key, source, field in (("inherited_xcomp", "xcomp_original_work_orders", "successor_candidate_work_packages"),
                               ("inherited_N", "n00_n17_original_work_orders", "successor_candidate_work_packages"),
                               ("inherited_slices", "xcomp_original_qualification_slices", "successor_packages")):
        require(crosswalk[key] == [{"id": x["id"], "packages": x[field]} for x in plan[source]], "inherited crosswalk differs")
    require(ledger["baseline"] == BASE and ledger["previous_reports_not_execution_evidence"] is True
            and ledger["old_workspace"] == "SOURCE_NOT_RECOVERED", "recovery provenance differs")
    for flag in ("independent_acceptance", "production_activation", "publication_authorized"):
        require(ledger.get(flag) is False, "ledger is not acceptance authority")
    require([r["id"] for r in ledger["packages"]] == ids, "ledger package inventory differs")
    for row, p in zip(ledger["packages"], packages):
        require(row["depends_on"] == p["depends_on"] and row["optional_research"] is p["optional_research"],
                "ledger dependency drift")
        require([c["id"] for c in row["controls"]] == [d["id"] for d in p["mandatory_discriminators"]],
                "ledger control drift")
    return {"packages": len(ids), "planned_paths": len(paths), "controls": len(controls)}


def clean_head(repo, head):
    require(repo.run("rev-parse", "HEAD").decode().strip() == head, "checkout moved")
    require(all(x.startswith(b"H ") for x in repo.run("ls-files", "-v", "-z").split(b"\0") if x),
            "hidden index entries")
    require(not repo.run("status", "--porcelain=v1", "--untracked-files=all"), "dirty checkout")


def audit(repo, head, tree, *, verify_all_blobs=False):
    from verification.integrity.reports import strict_json
    clean_head(repo, full_oid(head))
    verify_identity(repo.commit(BASE), BASE, TREE, PARENTS)
    verify_identity(repo.commit(head), head, tree)
    repo.run("merge-base", "--is-ancestor", BASE, head)
    before, after = git_inventory(repo, BASE), git_inventory(repo, head)
    pinned = {}
    for name, oid in PINNED.items():
        require(after.get(SCOPE + name) == ("100644", "blob", oid), "recovered contract changed: " + name)
        pinned[name] = repo.blob(oid)
    baseline = strict_json(pinned["baseline.v2.json"])
    require(baseline["commit"] == BASE and baseline["tree"] == TREE and tuple(baseline["parents"]) == PARENTS,
            "wrong baseline manifest")
    require(inventory(baseline["entries"]) == before and len(before) == 2819, "baseline tree inventory differs")
    require(set(baseline["allowed_modified_paths"]) == MODIFIABLE and tuple(baseline["protected_prefixes"]) == PROTECTED,
            "baseline protection policy differs")
    for prefix in PROTECTED:
        require(repo.entry(BASE, prefix.rstrip("/")) == repo.entry(head, prefix.rstrip("/")), "protected subtree differs: " + prefix)
    changes = compare_delta(before, after)
    require("PermanssonResearch.lean" in before, "missing research root")
    verify_research_append(repo.blob(before["PermanssonResearch.lean"][2]),
                           repo.blob(after["PermanssonResearch.lean"][2]), after)
    ledger = strict_json(repo.blob(after[SCOPE + "effective_status.v2.json"][2]))
    plan_counts = verify_plan(strict_json(pinned["workorders.v2.library.json"]),
                              strict_json(pinned["obligation_crosswalk.v2.json"]), ledger)
    observations = verify_main_observations(baseline["observed_main_push_workflows"])
    checked = set()
    for row in changes:
        oid = row["after"][2]
        if oid not in checked:
            repo.blob(oid)
            checked.add(oid)
    if verify_all_blobs:
        for _, _, oid in after.values():
            if oid not in checked:
                repo.blob(oid)
                checked.add(oid)
    clean_head(repo, head)
    return dict(format="Permansson.Research.UnifiedSourceCensus.v2", status="SOURCE_CENSUS_ONLY",
                head=head, tree=tree, baseline=BASE, tracked_files=len(after), changes=changes,
                unique_changed_or_requested_blobs_verified=len(checked), full_blob_audit=verify_all_blobs,
                plan_counts=plan_counts, ledger_statuses_are_not_execution_evidence=True,
                predecessor_workflow_observations=observations,
                standalone_predecessor_replays_executed=False, compiler_checked=False,
                independent_acceptance=False, production_activation=False, publication_authorized=False)


def main():
    sys.path.insert(0, str(ROOT))
    from verification.integrity.git_objects import GitRepo
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--head", required=True)
    parser.add_argument("--tree", required=True)
    parser.add_argument("--verify-all-blobs", action="store_true")
    args = parser.parse_args()
    repo = GitRepo(args.repo)
    try:
        print(json.dumps(audit(repo, args.head, args.tree, verify_all_blobs=args.verify_all_blobs),
                         ensure_ascii=True, sort_keys=True, allow_nan=False))
    finally:
        repo.close()


if __name__ == "__main__":
    main()
