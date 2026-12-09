"""Versioned source census for the unified candidate.

This verifies canonical Git objects and exact obligation identities.  It does
not execute a compiler, authenticate a provider, or grant review/release status.
Historical PR154 and PR155 runners keep their original source contracts.
"""
from __future__ import annotations

import argparse
from dataclasses import asdict
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from verification.integrity.ci_context import capture_context
from verification.integrity.git_objects import GitRepo
from verification.research.next_integration_inventory import lean_code

BASE = "5d15113348be61000e2bf764a3eaf1fd88c10099"
TREE = "b497c01599a45013812a6135de582a48da37556f"
PARENTS = (
    "1c082cc9b96daa8f4746fa7cc98efe3bc76af961",
    "16520b198626422274e3dd8408d83b413c34e48d",
)
HISTORICAL = {
    "PR154": ("1c082cc9b96daa8f4746fa7cc98efe3bc76af961",
              "551c1df8a22aa605aab3badfc85f06742ed1a854"),
    "PR155": (BASE, TREE),
}
SCOPE = ROOT / "research/post_v201/unified_integration"
FORMAT = "Permansson.Research.UnifiedSourceBaseline.v2"
CONTROL_COUNTS = [5,5,6,6,6,7,7,6,6,7,7,6,7,6,6,6,7,6,6,6,6,7,7,6,6,5,6,6,4,4,5]
AUTHORITY = {
    "compiled": False,
    "provider_executed": False,
    "installed_qualified": False,
    "independent_acceptance": False,
    "release_authorized": False,
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def strict_load(raw):
    require(type(raw) is bytes and len(raw) <= 8 * 1024 * 1024,
            "bounded UTF-8 bytes required")
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    def constant(_):
        raise ValueError("nonfinite JSON value")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=constant)


def portable_path(value):
    require(type(value) is str and value and not value.startswith("/")
            and "\\" not in value and ":" not in value and "\0" not in value
            and all(part not in ("", ".", "..") for part in value.split("/")),
            "invalid repository-relative path")
    return value


def inventory_rows(entries):
    return [
        {"path": path.decode("utf-8"), "mode": entry.mode,
         "type": entry.object_type, "sha": entry.oid}
        for path, entry in sorted(entries.items())
        if entry.object_type != "tree"
    ]


def check_inventory_rows(rows):
    require(type(rows) is list, "inventory must be a list")
    seen = set()
    for row in rows:
        require(type(row) is dict and set(row) == {"path", "mode", "type", "sha"},
                "invalid inventory record")
        path = portable_path(row["path"])
        require(path not in seen, "duplicate inventory path")
        seen.add(path)
        require(row["mode"] in ("100644", "100755", "120000", "160000")
                and row["type"] == ("commit" if row["mode"] == "160000" else "blob"),
                "inventory mode/type mismatch")
        require(type(row["sha"]) is str and re.fullmatch(r"[0-9a-f]{40}", row["sha"]),
                "invalid object identity")
    require(rows == sorted(rows, key=lambda row: row["path"].encode("utf-8")),
            "inventory must use byte-sorted Git paths")


def verify_baseline(repo, manifest):
    require(manifest.get("format") == FORMAT, "wrong census format")
    require(manifest.get("repository") == "HMarcusWH/PermanssonLean"
            and manifest.get("commit") == BASE and manifest.get("tree") == TREE
            and manifest.get("parents") == list(PARENTS), "baseline identity mismatch")
    commit = repo.commit(BASE)
    require(commit.tree == TREE and commit.parents == PARENTS,
            "canonical baseline commit differs")
    rows = manifest.get("inventory")
    check_inventory_rows(rows)
    actual = inventory_rows(repo.tree(BASE))
    require(rows == actual, "complete baseline path/blob inventory differs")
    require(len(rows) == 2819
            and sum(row["path"].startswith("PermanssonResearch/")
                    and row["path"].endswith(".lean") for row in rows) == 847,
            "baseline census differs")
    return rows


def verify_protection(repo, head, manifest):
    # The receiver's policy is independently pinned to baseline Git objects.
    # A caller cannot remove a guard simply by deleting a manifest entry.
    required = {
        "PermanssonLean", "PermanssonLean.lean", ".github/workflows",
        "application", "release", "archival", "paper", "paper2/v2.0.1",
        "lake-manifest.json", "lean-toolchain",
        "apps/permansson/application-successor/pyproject.toml",
        "apps/permansson/application-successor/src/permansson_app/data/capabilities.json",
        "apps/permansson/application-successor/src/permansson_app/data/claim_registry.json",
        "research/post_v201/workorders.json",
        "research/post_v201/next_integration/effective_status.v1.json",
        "verification/research/next_integration_qualification.py",
        "verification/research/successor_release_candidate.py",
        "research/post_v201/next_integration/successor_release_candidate.v1.json",
        "verification/application_successor/release_gate.py",
    }
    protected = manifest.get("protected")
    require(type(protected) is dict and set(protected) == required,
            "protected path set differs")
    baseline, candidate = repo.tree_entries(BASE), repo.tree_entries(head)
    repo.run("merge-base", "--is-ancestor", BASE, head)
    for path in sorted(required):
        old, new = baseline.get(path.encode()), candidate.get(path.encode())
        require(old is not None and new is not None
                and old.oid == protected[path] and new.oid == old.oid
                and old.mode == new.mode and old.object_type == new.object_type,
                "protected source changed: " + path)


def verify_historical_anchor(kind, head, tree):
    require(kind in HISTORICAL and (head, tree) == HISTORICAL[kind],
            "historical runner requires its exact original source")


def verify_exact_methods(expected, discovered):
    require(type(expected) is list and type(discovered) is list,
            "method identity lists required")
    require(all(type(x) is str and x for x in expected + discovered),
            "invalid method identity")
    require(len(expected) == len(set(expected))
            and len(discovered) == len(set(discovered)),
            "duplicate method identity")
    require(set(expected) == set(discovered),
            "required test identities differ")


def validate_workorders(plan):
    require(plan.get("baseline", {}).get("commit") == BASE
            and plan["baseline"].get("tree") == TREE, "workorder baseline differs")
    packages = plan.get("work_packages")
    require(type(packages) is list and len(packages) == 31, "31 work packages required")
    indexed = {p["id"]: p for p in packages}
    require(set(indexed) == {f"I{i:02}" for i in range(31)}
            and len(indexed) == len(packages), "exact work package identities required")
    optional = {p["id"] for p in packages if p.get("optional_research") is True}
    require(optional == {"I28", "I29", "I30"}
            and all(type(p.get("optional_research")) is bool for p in packages),
            "mandatory/research distinction differs")
    controls, paths = [], []
    for package in packages:
        require(type(package["depends_on"]) is list
                and len(package["depends_on"]) == len(set(package["depends_on"])),
                "duplicate or invalid dependency")
        for dep in package["depends_on"]:
            require(dep in indexed and dep != package["id"], "unknown/self dependency")
            require(package["optional_research"] or dep not in optional,
                    "mandatory package depends on optional research")
        controls.extend(item["id"] for item in package["mandatory_discriminators"])
        paths.extend(portable_path(path) for path in package["proposed_paths"])
    expected_controls = {f"I{i:02}.D{j:02}" for i, count in enumerate(CONTROL_COUNTS)
                         for j in range(1, count + 1)}
    require(set(controls) == expected_controls and len(set(controls)) == len(controls),
            "exact unique discriminator inventory required")
    require(len(paths) == len(set(paths)), "duplicate proposed path")
    visiting, done = set(), set()
    def visit(ident):
        require(ident not in visiting, "workorder dependency cycle")
        if ident in done:
            return
        visiting.add(ident)
        for dep in indexed[ident]["depends_on"]:
            visit(dep)
        visiting.remove(ident)
        done.add(ident)
    for ident in indexed:
        visit(ident)
    return {"packages": len(packages), "mandatory": 28, "research_gated": 3,
            "planned_controls": len(controls), "proposed_paths": len(paths)}


def verify_root_imports(repo, head):
    entries = repo.tree(head)
    root = entries.get(b"PermanssonResearch.lean")
    require(root is not None and root.object_type == "blob", "research root absent")
    source = lean_code(repo.blob(root.oid).decode("utf-8"))
    imports = []
    for line in source.splitlines():
        stripped = line.strip()
        if stripped.startswith("import "):
            imports.extend(stripped[7:].split())
    modules = {
        path.decode("utf-8")[:-5].replace("/", ".")
        for path, entry in entries.items()
        if path.startswith(b"PermanssonResearch/") and path.endswith(b".lean")
        and entry.object_type == "blob"
    }
    selected = [name for name in imports if name.startswith("PermanssonResearch.")]
    require(len(selected) == len(set(selected)), "duplicate research root import")
    require(set(selected) == modules, "exact research import coverage differs")
    return len(modules)


def source_report(repo, head, tree, manifest, plan, event_file=None):
    ctx = capture_context(repo, head, event_file)
    require(ctx.checked_tree == tree, "requested source tree differs")
    require(not repo.run("status", "--porcelain", "--untracked-files=all"),
            "source checkout is not clean")
    verify_baseline(repo, manifest)
    verify_protection(repo, head, manifest)
    result = {
        "format": "Permansson.Research.UnifiedSourceCensus.v2",
        "source": asdict(ctx),
        "baseline": {"commit": BASE, "tree": TREE},
        "protected_source": "PRESERVED",
        "research_modules": verify_root_imports(repo, head),
        "obligations": validate_workorders(plan),
        "scope": "canonical source identity and planned obligations only",
        "authority": dict(AUTHORITY),
        "historical_execution": "NOT_PERFORMED_BY_THIS_CENSUS",
    }
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--head", required=True)
    parser.add_argument("--tree", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    destination = args.output.resolve()
    require(destination != ROOT and ROOT not in destination.parents,
            "write detached reports outside the source checkout")
    repo = GitRepo(ROOT)
    try:
        result = source_report(
            repo, args.head, args.tree,
            strict_load((SCOPE / "baseline.v2.json").read_bytes()),
            strict_load((SCOPE / "workorders.v2.json").read_bytes()),
            os.getenv("GITHUB_EVENT_PATH") if os.getenv("GITHUB_ACTIONS") == "true" else None,
        )
        with destination.open("xb") as stream:
            stream.write((json.dumps(result, indent=2, sort_keys=True) + "\n").encode())
    finally:
        repo.close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
