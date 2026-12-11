"""Historical role, tree closure, rights and archive distinctions for I01."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from verification.research.unified_provider_census import DIRECTORY, read, validate, validate_recorded


class UnifiedProviderCensusTests(unittest.TestCase):
    def arguments(self):
        return [(DIRECTORY / "source_inventory.v1.json").read_bytes(), read("source_inventory.v2.json"),
                read("provider_ownership.v2.json"), read("release_sources.v2.json"),
                read("historical_pointer_verification.v2.json")]

    def test_complete_five_trees_and_all_153_pointer_records(self):
        result = validate_recorded()
        self.assertEqual(result["historical_source_pointers"], 110)
        self.assertEqual(result["environment_rights_records"], 43)
        self.assertEqual(result["complete_current_leaf_objects"], 11599)

    def test_wrong_historical_role_even_when_source_blob_agrees(self):
        args = self.arguments()
        old = json.loads(args[0])
        old["snapshots"]["ZE"] = old["snapshots"]["ZG"]
        args[0] = json.dumps(old).encode()
        with self.assertRaises(ValueError):
            validate(*args)
        args = self.arguments()
        next(o for o in args[2]["owners"] if o["id"] == "foreign-gram")["source_role"] = "ZG"
        with self.assertRaises(ValueError):
            validate(*args)

    def test_same_target_blob_does_not_authorize_changed_dependency_tree(self):
        args = self.arguments()
        snapshot = args[1]["observed_current"]["HMarcusWH/zeta-23-lean"]
        next(e for e in snapshot["inventory"] if e["path"] == "lake-manifest.json")["sha"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "tree"):
            validate(*args)

    def test_latest_ref_or_truncated_tree_is_not_an_immutable_pin(self):
        for key, value in (("commit", "main"), ("truncated", True)):
            args = self.arguments()
            args[1]["observed_current"]["HMarcusWH/FFBBP"][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                validate(*args)

    def test_unresolved_rights_cannot_self_promote(self):
        args = self.arguments()
        next(o for o in args[2]["owners"] if o["id"] == "finite-law")["rights_status"] = "APPROVED"
        with self.assertRaises(ValueError):
            validate(*args)
        args = self.arguments()
        args[3]["ffbbp_distribution"] = "ALLOWED"
        with self.assertRaises(ValueError):
            validate(*args)

    def test_old_native_replay_is_not_new_installed_archive_qualification(self):
        args = self.arguments()
        args[3]["releases"][0]["previous_native_observation_counts_as_package_qualification"] = True
        with self.assertRaises(ValueError):
            validate(*args)
        args = self.arguments()
        args[3]["releases"][0]["archive_sha256"] = "a" * 64
        with self.assertRaises(ValueError):
            validate(*args)

    def test_equal_record_count_with_foreign_pointer_rejected(self):
        args = self.arguments()
        args[4]["historical_pointer_records"][0]["path"] = "wrong/path"
        with self.assertRaises(ValueError):
            validate(*args)

    def test_source_reference_cannot_promote_compiler_or_release_authority(self):
        for key in ("native_executed", "receiving_proof_compiled", "package_qualified", "release_authorized"):
            args = self.arguments()
            args[1]["authority"][key] = True
            with self.subTest(key=key), self.assertRaises(ValueError):
                validate(*args)


if __name__ == "__main__":
    unittest.main()
