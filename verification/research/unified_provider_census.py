"""Validate complete immutable inventories without treating them as admission.

Optional local replay reads exact Git objects from receiver-selected object
databases. It neither downloads dependencies nor executes provider code.
"""
from hashlib import sha1, sha256
import json
from pathlib import Path
import re

from research.post_v201.compatibility.census import _git, verify_snapshot

ROOT = Path(__file__).resolve().parents[2]
DIRECTORY = ROOT / "research/post_v201/compatibility"
HISTORICAL_SHA256 = "638a35d872b645b27be4c709e5669b5d03f5a761a42377fd16bbd9692e18465a"
CURRENT = {
    "HMarcusWH/PermanssonLean": ("5d15113348be61000e2bf764a3eaf1fd88c10099", "b497c01599a45013812a6135de582a48da37556f", 2819),
    "HMarcusWH/FFBBP": ("fe4a5acfa0e3ee914499cf028563ac6837c7900f", "57ad39d1b945ddbf01e8b7ca8b648fe92ebbc363", 272),
    "HMarcusWH/zeta-23-lean": ("f6471f0e2027e2aaaca1315e0768826ee01e5840", "89aef9e06243f00bd8c904f26c28a6906a3539d9", 7399),
    "HMarcusWH/Riemann-Encabulator": ("1b8d6de69ccd97002cb3cc40a3371183bd6850ec", "dd17ee483ce1f95a9e893584b18a3e6e225e5314", 128),
    "HMarcusWH/Riemann-Encabulator-2": ("488b503371d1d573824d6c4b9493afd468dec7fa", "24cbf774bccb938875b2f7c09977b2480762d5e1", 981),
}
ROLES = {"P", "PH", "Z", "ZP", "E1", "E2", "F", "FH", "ZE", "ZG"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(name):
    return json.loads((DIRECTORY / name).read_bytes())


def tree_digest(entries):
    """Reconstruct Git tree objects from the complete leaf inventory.

    This validates all directory identities, not merely a count of filenames.
    Git's directory ordering uses a slash as the tree-name terminator.
    """
    root = {}
    for entry in entries:
        require(type(entry) is dict and set(entry) == {"path", "mode", "type", "sha"},
                "invalid tree entry fields")
        path = entry["path"]
        require(type(path) is str and path and "\0" not in path and
                all(p not in ("", ".", "..") for p in path.split("/")), "invalid canonical Git path")
        require(entry["mode"] in {"100644", "100755", "120000", "160000"} and
                entry["type"] == ("commit" if entry["mode"] == "160000" else "blob") and
                re.fullmatch(r"[0-9a-f]{40}", entry["sha"]) is not None, "invalid Git leaf identity")
        folder = root
        parts = path.split("/")
        for component in parts[:-1]:
            folder = folder.setdefault(component, {})
            require(type(folder) is dict, "file/directory path collision")
        require(parts[-1] not in folder, "duplicate path or directory collision")
        folder[parts[-1]] = (entry["mode"], entry["sha"])

    def digest(folder):
        rows = []
        for name, value in folder.items():
            if type(value) is dict:
                mode, identity, is_tree = "40000", digest(value), True
            else:
                mode, identity = value
                is_tree = False
            rows.append((name.encode("utf-8") + (b"/" if is_tree else b"\0"),
                         mode.encode("ascii") + b" " + name.encode("utf-8") + b"\0" + bytes.fromhex(identity)))
        body = b"".join(record for _, record in sorted(rows))
        return sha1(b"tree " + str(len(body)).encode("ascii") + b"\0" + body).hexdigest()
    return digest(root)


def validate(historical_bytes, inventory, ownership, releases, pointer_report):
    require(type(historical_bytes) is bytes and sha256(historical_bytes).hexdigest() == HISTORICAL_SHA256,
            "historical source roles or environment records changed")
    historical = json.loads(historical_bytes)["snapshots"]
    require(set(historical) == ROLES and sum(len(s["sources"]) for s in historical.values()) == 110
            and sum(len(s["environment_files"]) for s in historical.values()) == 43,
            "historical scope must retain all source and environment pointers")
    require(inventory["format"] == "Permansson.Research.PinnedSourceInventory.v2" and
            set(inventory["observed_current"]) == set(CURRENT) and
            inventory["historical_roles_preserved"] is True, "current repository set changed")
    for repository, (commit, tree, count) in CURRENT.items():
        snapshot = inventory["observed_current"][repository]
        require(snapshot["commit"] == commit and snapshot["tree"] == tree and
                snapshot["truncated"] is False and len(snapshot["inventory"]) == count,
                "latest ref, truncated tree or selected pin substitution")
        require(tree_digest(snapshot["inventory"]) == tree, "complete dependency tree differs")
    require(all(v is False for k, v in inventory["authority"].items() if k != "observation"),
            "tree observation cannot promote execution, package or release status")
    require(ownership["format"] == "Permansson.Research.ProviderOwnership.v2" and ownership["active"] is False,
            "provider ownership must remain an inactive candidate")
    owners = {item["id"]: item for item in ownership["owners"]}
    require(set(owners) == {"finite-law", "exact-arithmetic", "legacy-arithmetic", "foreign-gram", "native-consumer"},
            "registered mathematical owner set changed")
    require(owners["finite-law"]["source_role"] == "F" and
            owners["finite-law"]["source_axioms"] == "EMPTY_TRANSITIVE_AXIOM_SET_REQUIRED" and
            owners["finite-law"]["rights_status"] == "REFERENCE_ONLY_PENDING_EXPLICIT_DISTRIBUTION_PERMISSION" and
            all(o["source_vendoring"] is False for o in owners.values()),
            "constructive source policy or unresolved distribution rights promoted")
    require(owners["foreign-gram"]["source_role"] == "ZE", "ZG reference cannot replace selected ZE replay")
    require(releases["active"] is False and releases["release_authorized"] is False and
            releases["ffbbp_distribution"] == "DISABLED_PENDING_EXACT_PERMISSION", "release/rights activation denied")
    require({x["role"] for x in releases["releases"]} == {"E1", "E2"}, "native release source set changed")
    for item in releases["releases"]:
        expected = historical[item["role"]]
        require(item["source_commit"] == expected["commit"] and item["source_tree"] == expected["tree"] and
                item["source_environment"] == expected["environment_files"], "native source/lock identity differs")
        require(item["archive_sha256"] is None and item["binary_sha256"] is None and
                item["archive_matches_source"] == "NOT_EXECUTED" and
                item["installed_native_qualification"] == "NOT_EXECUTED" and
                item["previous_native_observation_counts_as_package_qualification"] is False,
                "historical source observation is not new archive qualification")
    expected_records = []
    for role, snapshot in historical.items():
        for section in ("sources", "environment_files"):
            for entry in snapshot[section]:
                expected_records.append((role, snapshot["repository"], snapshot["commit"], snapshot["tree"],
                                         section, entry["path"], entry["blob"], entry["sha256"]))
    actual_records = [tuple(row[k] for k in ("snapshot", "repository", "commit", "tree", "section", "path", "blob", "sha256"))
                      for row in pointer_report["historical_pointer_records"]]
    require(sorted(actual_records) == sorted(expected_records), "recorded source verification is incomplete or changed")
    require(pointer_report["historical_inventory_sha256"] == HISTORICAL_SHA256 and
            all(x is False for x in pointer_report["authority"].values()), "pointer record cannot authorize execution")
    return {"current_repositories": 5, "historical_roles": 10,
            "historical_source_pointers": 110, "environment_rights_records": 43,
            "complete_current_leaf_objects": sum(v[2] for v in CURRENT.values()),
            "scope": "RECORDED_SOURCE_IDENTITIES_NO_PROVIDER_ADMISSION"}


def validate_recorded():
    return validate((DIRECTORY / "source_inventory.v1.json").read_bytes(), read("source_inventory.v2.json"),
                    read("provider_ownership.v2.json"), read("release_sources.v2.json"),
                    read("historical_pointer_verification.v2.json"))


def replay_local(checkouts):
    """Verify all 153 original byte records and all five complete current trees."""
    validate_recorded()
    require(set(checkouts) == set(CURRENT), "every exact source database is required")
    historical = read("source_inventory.v1.json")["snapshots"]
    result = {key: verify_snapshot(snapshot, checkouts[snapshot["repository"]])
              for key, snapshot in historical.items()}
    inventory = read("source_inventory.v2.json")["observed_current"]
    for repository, snapshot in inventory.items():
        checkout = checkouts[repository]
        actual = _git(checkout, "ls-tree", "-rz", snapshot["commit"])
        observed = []
        for record in actual.split(b"\0"):
            if not record:
                continue
            meta, name = record.split(b"\t", 1)
            mode, kind, oid = meta.decode("ascii").split()
            observed.append({"path": name.decode("utf-8"), "mode": mode, "type": kind, "sha": oid})
        require(sorted(observed, key=lambda x: x["path"]) == sorted(snapshot["inventory"], key=lambda x: x["path"]),
                "local Git source tree differs from complete frozen observation")
    return {"historical_byte_replays": result, "current_tree_replays": list(inventory),
            "native_execution": False, "package_qualified": False, "release_authorized": False}
