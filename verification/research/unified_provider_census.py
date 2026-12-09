"""I01 receiving-side source census. Source identity is not provider admission.

Reuse the immutable v1 inventory and canonical GitRepo reader. The v2 records
separate historical roles, selected native replay pins, current observations,
package metadata, actual archive qualification, and redistribution authority.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
DIR = "research/post_v201/compatibility/"
LEGACY_PINS = {
    "source_inventory.v1.json": "53ad97ffcacdc3cd40ef72bde461eebe6f16ff8b",
    "toolchain_matrix.v1.json": "1a1b8773ea0f884b1e68aaab9c26785afe3a8092",
    "provider_replay_reference.v1.json": "7e413978c7d717317cf5a975c1df44ef370a8015",
}
REPOSITORIES = frozenset(("HMarcusWH/PermanssonLean", "HMarcusWH/FFBBP", "HMarcusWH/zeta-23-lean",
                          "HMarcusWH/Riemann-Encabulator", "HMarcusWH/Riemann-Encabulator-2"))
HISTORICAL_IDS = frozenset(("P", "PH", "Z", "ZP", "E1", "E2", "F", "FH", "ZE", "ZG"))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def exact_hex(value, size):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(size) + r"}", value),
            "expected immutable hexadecimal identity")
    return value


def identity(source):
    require(source["repository"] in REPOSITORIES, "unexpected provider repository")
    return source["repository"], exact_hex(source["commit"], 40), exact_hex(source["tree"], 40)


def historical_identity(s):
    return (*identity(s), s["snapshot_role"])


def verify_observations(legacy, registry):
    require(registry["format"] == "Permansson.Research.PinnedSourceInventory.v2" and
            registry["legacy_git_blobs"] == LEGACY_PINS, "wrong source inventory version or parent")
    snapshots = legacy["snapshots"]
    require(set(snapshots) == HISTORICAL_IDS and set(registry["historical_observations"]) == HISTORICAL_IDS,
            "historical snapshot inventory differs")
    sources, environments = 0, 0
    for sid, source in snapshots.items():
        obs = registry["historical_observations"][sid]
        require(historical_identity(source) == historical_identity(obs), "historical source role or identity differs: " + sid)
        n, m = len(source["sources"]), len(source["environment_files"])
        require(obs["source_records"] == n and obs["environment_records"] == m and obs["matched_records"] == n+m,
                "historical record coverage differs: " + sid)
        require(obs["status"] == "REMOTE_TREE_AND_SELECTED_BLOB_IDS_MATCH" and obs["tree_truncated"] is False
                and obs["raw_sha256_recomputed"] is False and obs["provider_admitted"] is False,
                "remote source observation promoted: " + sid)
        require(type(obs["tracked_leaves"]) is int and obs["tracked_leaves"] > 0, "invalid tree census")
        sources += n
        environments += m
    require((sources, environments) == (110, 43), "historical source record count differs")
    mains = registry["observed_mains"]
    require(len(mains) == len(REPOSITORIES) and {identity(row)[0] for row in mains} == REPOSITORIES,
            "current observed mains inventory differs")
    for row in mains:
        require(row["role"] == "OBSERVED_MAIN_NOT_PROVIDER_ADMISSION" and row["tree_truncated"] is False
                and row["provider_admitted"] is False and type(row["tracked_leaves"]) is int
                and row["tracked_leaves"] > 0, "current main promoted or incomplete")
    return {"historical_snapshots": len(snapshots), "source_records": sources, "environment_records": environments,
            "current_mains": len(mains), "status": "REMOTE_OBSERVATION_CONSISTENCY_ONLY", "provider_admitted": False}


def replay_selection(legacy, matrix, reference):
    """Use the actual replay matrix and observed reference, not a current tip or failed FH."""
    s = legacy["snapshots"]
    r = {x["operation"]: x for x in reference["records"]}
    require(len(r) == len(reference["records"]), "duplicate replay operation")
    expected = {}
    def source(sid):
        a = s[sid]
        return dict(role=sid, repository=a["repository"], commit=a["commit"], tree=a["tree"])
    f = matrix["profiles"]["ffbbp"]["source"]
    expected["ffbbp"] = [dict(role="F_REPLAY40", **f)]
    expected["opica"] = [source("ZP"), source("Z")]
    expected["portable-linear"] = [source("ZE"), source("E2")]
    expected["signed-gram"] = [source("ZE"), source("E2")]
    expected["encabulator-native"] = [source("E1"), source("E2")]
    for name in ("ffbbp", "opica", "portable-linear", "signed-gram"):
        first = expected[name][0]
        identity(first)
        require((r[name]["source_commit"], r[name]["source_tree"]) == (first["commit"], first["tree"]),
                "historical replay reference disagrees with matrix")
        if len(expected[name]) == 2:
            require(r[name]["host_commit"] == expected[name][1]["commit"], "historical replay host differs")
    for i, key in enumerate(("v1", "v2")):
        native = r["encabulator-native"]["provenance"][key]
        selected = expected["encabulator-native"][i]
        require((native["commit"], native["tree"]) == (selected["commit"], selected["tree"]), "native generation pin differs")
    return expected


def verify_replay_selection(expected, observed):
    require(set(expected) == set(observed), "selected operations differ")
    for op, pins in expected.items():
        for p in observed[op]:
            identity(p)
        require(observed[op] == pins, "selected replay role or closure differs: " + op)
    return {"status": "PIN_SELECTION_ONLY", "new_native_replay_executed": False, "provider_admitted": False}


def verify_local_snapshot(repo, source):
    """Hash-check actual Git objects for the exact v1 source and environment records."""
    _, head, tree = identity(source)
    commit = repo.commit(head)
    require(commit.oid == head and commit.tree == tree, "foreign source commit/tree")
    entries = repo.tree(head)
    checked = 0
    for row in source["sources"] + source["environment_files"]:
        path = row["path"].encode("utf-8", "strict")
        e = entries.get(path)
        require(e is not None and e.object_type == "blob" and e.oid == exact_hex(row["blob"], 40),
                "selected source or environment blob differs")
        require(sha256(repo.blob(e.oid)).hexdigest() == exact_hex(row["sha256"], 64), "selected raw bytes differ")
        checked += 1
    return {"commit": head, "tree": tree, "checked_records": checked, "status": "CANONICAL_SOURCE_BYTES_ONLY",
            "compiled": False, "provider_admitted": False, "redistribution_authorized": False}


def verify_authority(ownership, releases):
    require(ownership["format"] == "Permansson.Research.ProviderOwnership.v2" and
            releases["format"] == "Permansson.Research.ReleaseSources.v2", "unknown policy version")
    rows = ownership["repositories"]
    require(len(rows) == len(REPOSITORIES) and {row["repository"] for row in rows} == REPOSITORIES,
            "provider ownership inventory differs")
    for row in rows:
        require(row["new_packaging_authorized"] is False and row["new_execution_authorized"] is False,
                "ownership record grants unauthorized rights")
    ff = next(row for row in rows if row["repository"] == "HMarcusWH/FFBBP")
    require(ff["rights_status"] == "NO_PROJECT_WIDE_LICENSE_SELECTED" and ff["private_runtime_in_scope"] is False
            and ff["strict_allowed_axioms"] == [], "FFBBP rights or proof policy weakened")
    packages = releases["packages"]
    require(len(packages) == 3 and {(row["repository"], row["name"], row["version"]) for row in packages} == {
        ("HMarcusWH/PermanssonLean", "permansson-application-successor-recovery", "0.2.0"),
        ("HMarcusWH/Riemann-Encabulator", "riemann-encabulator", "1.0.0-rc.1"),
        ("HMarcusWH/Riemann-Encabulator-2", "riemann-encabulator-2", "2.0.0-alpha.1")},
        "package generation inventory differs")
    for row in packages:
        require(row["archive_verified_in_recovery"] is False and row["installed_in_recovery"] is False
                and row["qualified_in_recovery"] is False and row["new_release_authorized"] is False,
                "source listing or old replay promoted to new package qualification")
    return {"status": "AUTHORITY_BOUNDARY_ONLY", "new_qualification": False, "new_redistribution": False}


def load_registry(repo, head):
    from verification.integrity.reports import strict_json
    docs = {}
    for name in (*LEGACY_PINS, "source_inventory.v2.json", "provider_ownership.v2.json", "release_sources.v2.json"):
        e = repo.entry(head, DIR + name)
        require(e is not None and e.object_type == "blob", "missing provider registry input")
        if name in LEGACY_PINS:
            require(e.oid == LEGACY_PINS[name], "historical provider input changed: " + name)
        docs[name] = strict_json(repo.blob(e.oid))
    legacy, v2 = docs["source_inventory.v1.json"], docs["source_inventory.v2.json"]
    result = verify_observations(legacy, v2)
    result["replay"] = verify_replay_selection(replay_selection(legacy, docs["toolchain_matrix.v1.json"],
                                                                  docs["provider_replay_reference.v1.json"]), v2["selected_replays"])
    result["authority"] = verify_authority(docs["provider_ownership.v2.json"], docs["release_sources.v2.json"])
    return legacy, result


def main():
    sys.path.insert(0, str(ROOT))
    from verification.integrity.git_objects import GitRepo
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--head", required=True)
    parser.add_argument("--snapshot", choices=sorted(HISTORICAL_IDS))
    parser.add_argument("--source-repo", type=Path)
    args = parser.parse_args()
    require((args.snapshot is None) == (args.source_repo is None), "snapshot and local source repo must be paired")
    receiver = GitRepo(ROOT)
    try:
        legacy, result = load_registry(receiver, exact_hex(args.head, 40))
        if args.snapshot:
            foreign = GitRepo(args.source_repo)
            try:
                result["local_snapshot"] = verify_local_snapshot(foreign, legacy["snapshots"][args.snapshot])
            finally:
                foreign.close()
        print(json.dumps(result, sort_keys=True, allow_nan=False))
    finally:
        receiver.close()


if __name__ == "__main__":
    main()
