"""I01 contract controls. Fixtures are not evidence of actual foreign replay."""
import copy
from hashlib import sha256
import json
from types import SimpleNamespace
import unittest

import unified_provider_census as p


A, B, C = "a" * 40, "b" * 40, "c" * 40


def data(name):
    return json.loads((p.ROOT / p.DIR / name).read_bytes())


def fixtures():
    registry = data("source_inventory.v2.json")
    # Use the observed registry as a fixture for cardinalities and role checks.
    # The actual immutable v1 bytes are loaded by load_registry on a checkout.
    legacy = {"snapshots": {k: dict(repository=v["repository"], commit=v["commit"], tree=v["tree"],
                                    snapshot_role=v["snapshot_role"], sources=[{}]*v["source_records"],
                                    environment_files=[{}]*v["environment_records"])
                            for k, v in registry["historical_observations"].items()}}
    selected = registry["selected_replays"]
    f = selected["ffbbp"][0]
    matrix = {"profiles": {"ffbbp": {"source": {k:f[k] for k in ("repository", "commit", "tree")}}}}
    refs = []
    for op in ("ffbbp", "opica", "portable-linear", "signed-gram"):
        pins = selected[op]
        row = dict(operation=op, source_commit=pins[0]["commit"], source_tree=pins[0]["tree"])
        if len(pins) > 1:
            row["host_commit"] = pins[1]["commit"]
        refs.append(row)
    refs.append(dict(operation="encabulator-native", provenance={k:{a:v[a] for a in ("commit", "tree")}
                    for k,v in zip(("v1", "v2"), selected["encabulator-native"])}))
    return legacy, registry, matrix, {"records": refs}


class ProviderContractTests(unittest.TestCase):
    def test_historical_and_main_observation_counts(self):
        legacy, registry, _, _ = fixtures()
        found = p.verify_observations(legacy, registry)
        self.assertEqual((found["historical_snapshots"], found["source_records"], found["environment_records"], found["current_mains"]), (10,110,43,5))
        self.assertFalse(found["provider_admitted"])

    def test_historical_role_not_current_main(self):
        legacy, registry, _, _ = fixtures()
        for field, value in (("snapshot_role", "LATEST_MAIN"), ("commit", A), ("tree", B), ("matched_records", 0)):
            bad = copy.deepcopy(registry)
            bad["historical_observations"]["ZE"][field] = value
            with self.assertRaises(ValueError):
                p.verify_observations(legacy, bad)

    def test_incomplete_or_promoted_observation(self):
        legacy, registry, _, _ = fixtures()
        for field, value in (("tree_truncated", True), ("provider_admitted", True), ("raw_sha256_recomputed", True)):
            bad = copy.deepcopy(registry)
            bad["historical_observations"]["P"][field] = value
            with self.assertRaises(ValueError):
                p.verify_observations(legacy, bad)
        registry["observed_mains"][0] = registry["observed_mains"][1]
        with self.assertRaises(ValueError):
            p.verify_observations(legacy, registry)

    def test_replay_matrix_and_reference_not_repin(self):
        legacy, registry, matrix, ref = fixtures()
        expected = p.replay_selection(legacy, matrix, ref)
        self.assertEqual(expected, registry["selected_replays"])
        report = p.verify_replay_selection(expected, registry["selected_replays"])
        self.assertFalse(report["new_native_replay_executed"])
        self.assertFalse(report["provider_admitted"])
        for op, old_role in (("signed-gram", "ZG"), ("ffbbp", "FH"), ("opica", "P")):
            bad = copy.deepcopy(expected)
            old = legacy["snapshots"][old_role]
            bad[op][0] = dict(role=old_role, **{k:old[k] for k in ("repository", "commit", "tree")})
            with self.assertRaisesRegex(ValueError, "role or closure"):
                p.verify_replay_selection(expected, bad)

    def test_matrix_wrong_host_and_latest_ref(self):
        legacy, registry, matrix, ref = fixtures()
        wrong = copy.deepcopy(ref)
        next(r for r in wrong["records"] if r["operation"] == "opica")["host_commit"] = A
        with self.assertRaisesRegex(ValueError, "host"):
            p.replay_selection(legacy, matrix, wrong)
        for bad in ("main", "refs/heads/main", A[:8]):
            source = dict(repository="HMarcusWH/FFBBP", commit=bad, tree=B)
            with self.assertRaises(ValueError):
                p.identity(source)

    def test_same_source_blob_different_dependency_closure(self):
        raw, lock = b"theorem bytes", b"pinned lock"
        source = dict(repository="HMarcusWH/FFBBP", commit=A, tree=B,
                      sources=[dict(path="X.lean", blob=A, sha256=sha256(raw).hexdigest())],
                      environment_files=[dict(path="lake-manifest.json", blob=C, sha256=sha256(lock).hexdigest())])
        class FixtureReader:
            def commit(self, head):
                return SimpleNamespace(oid=head, tree=B)
            def tree(self, head):
                return {b"X.lean":SimpleNamespace(oid=A, object_type="blob"),
                        b"lake-manifest.json":SimpleNamespace(oid=C, object_type="blob")}
            def blob(self, oid):
                return raw if oid == A else lock
        result = p.verify_local_snapshot(FixtureReader(), source)
        self.assertEqual(result["checked_records"],2)
        self.assertFalse(result["compiled"])
        for field, value in (("blob", B), ("sha256", "0"*64)):
            wrong = copy.deepcopy(source)
            wrong["environment_files"][0][field] = value
            with self.assertRaises(ValueError):
                p.verify_local_snapshot(FixtureReader(), wrong)
        wrong = copy.deepcopy(source)
        wrong["tree"] = C
        with self.assertRaisesRegex(ValueError, "foreign"):
            p.verify_local_snapshot(FixtureReader(), wrong)

    def test_rights_and_package_observation_boundary(self):
        ownership, releases = data("provider_ownership.v2.json"), data("release_sources.v2.json")
        result = p.verify_authority(ownership,releases)
        self.assertFalse(result["new_qualification"])
        self.assertFalse(result["new_redistribution"])

    def test_rights_and_strict_axiom_mutations(self):
        ownership, releases = data("provider_ownership.v2.json"), data("release_sources.v2.json")
        for field,value in (("new_packaging_authorized", True), ("rights_status", "PUBLIC_IS_LICENSE"),
                            ("strict_allowed_axioms", ["propext"]), ("private_runtime_in_scope", True)):
            bad = copy.deepcopy(ownership)
            next(r for r in bad["repositories"] if r["repository"] == "HMarcusWH/FFBBP")[field] = value
            with self.assertRaises(ValueError):
                p.verify_authority(bad,releases)

    def test_prior_replay_is_not_archive_install_qualification(self):
        ownership, releases = data("provider_ownership.v2.json"), data("release_sources.v2.json")
        for field in ("archive_verified_in_recovery", "installed_in_recovery", "qualified_in_recovery", "new_release_authorized"):
            bad = copy.deepcopy(releases)
            bad["packages"][1][field] = True
            with self.assertRaisesRegex(ValueError, "promoted"):
                p.verify_authority(ownership,bad)
        bad = copy.deepcopy(releases)
        bad["packages"][2]["version"] = "1.0.0-rc.1"
        with self.assertRaisesRegex(ValueError, "generation"):
            p.verify_authority(ownership,bad)
        releases["packages"].pop()
        with self.assertRaises(ValueError):
            p.verify_authority(ownership,releases)


if __name__ == "__main__":
    unittest.main()
