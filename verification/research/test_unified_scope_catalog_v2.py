"""The selected controls must remain the actual complete planned identities."""
from copy import deepcopy
import unittest

from verification.research import unified_scope_catalog_v2 as s
from verification.research.locked_test_environment import locked_test_python


class UnifiedScopeCatalogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.work = s.load("workorders.v2.json")
        cls.crosswalk = s.load("control_crosswalk.v2.json")
        cls.methods = s.discover(python=locked_test_python())

    def test_exact_planned_controls_reference_real_area_and_method(self):
        rows = s.check_controls(self.work, self.crosswalk, self.methods)
        self.assertEqual(len(rows), 186)
        self.assertEqual({r["package"] for r in rows}, {p["id"] for p in self.work["work_packages"]})

    def test_same_count_foreign_discriminator_or_test_cannot_fill_scope(self):
        changed = deepcopy(self.crosswalk)
        changed["rows"][0]["id"] = "I00.D99"
        with self.assertRaises(ValueError): s.check_controls(self.work, changed, self.methods)
        changed = deepcopy(self.crosswalk)
        changed["rows"][0]["actual_tests"][0]["method"] = "test_fiction.Fiction.test_exists"
        with self.assertRaises(ValueError): s.check_controls(self.work, changed, self.methods)

    def test_wrong_area_or_source_path_cannot_borrow_a_test_identity(self):
        for field, value in (("area", "application"), ("path", "verification/research/elsewhere.py")):
            changed = deepcopy(self.crosswalk)
            changed["rows"][0]["actual_tests"][0][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                s.check_controls(self.work, changed, self.methods)

    def test_optional_discriminators_do_not_discharge_kernel_or_review_gates(self):
        rows = {r["id"]: r for r in self.crosswalk["rows"]}
        for ident in [f"I05.D{i:02d}" for i in range(1, 6)]:
            self.assertEqual(rows[ident]["actual_tests"], [])
            self.assertEqual(rows[ident]["status"], "REQUIRES_REAL_KERNEL_INFRASTRUCTURE")
            self.assertEqual(rows[ident]["runtime_kernel_harness"], s.kernel_harness_mapping(ident))
        for package in ("I28", "I29"):
            for i in range(1, 5):
                row = rows[f"{package}.D{i:02d}"]
                self.assertEqual(len(row["actual_tests"]), 1)
                self.assertEqual(row["status"], "SCOPED_CANDIDATE_DISCRIMINATOR_MAPPED")
                self.assertEqual(row["execution"], "DETACHED_CURRENT_SOURCE_OBSERVATION_REQUIRED")
                self.assertFalse(row["independent_acceptance"])
        changed = deepcopy(self.crosswalk); changed["rows"][0]["independent_acceptance"] = True
        with self.assertRaises(ValueError): s.check_controls(self.work, changed, self.methods)

    def test_kernel_harness_cannot_be_removed_rebound_or_promoted_by_default_tests(self):
        for field, value in (("control_id", "I05.D99"),
                             ("path", "verification/research/test_provider_process_tree.py"),
                             ("qualified_by_default_test_discovery", True),
                             ("production_admitted", True)):
            changed = deepcopy(self.crosswalk)
            row = next(r for r in changed["rows"] if r["id"] == "I05.D01")
            row["runtime_kernel_harness"][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                s.check_controls(self.work, changed, self.methods)


if __name__ == "__main__":
    unittest.main()
