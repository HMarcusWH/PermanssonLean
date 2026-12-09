"""The selected controls must remain the actual complete planned identities."""
from copy import deepcopy
import unittest

from verification.research import unified_scope_catalog_v2 as s


class UnifiedScopeCatalogTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.work = s.load("workorders.v2.json")
        cls.crosswalk = s.load("control_crosswalk.v2.json")
        cls.methods = s.discover()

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

    def test_unavailable_kernel_and_optional_theorems_keep_explicit_gaps(self):
        rows = {r["id"]: r for r in self.crosswalk["rows"]}
        for ident in [f"I05.D{i:02d}" for i in range(1, 6)]:
            self.assertEqual(rows[ident]["actual_tests"], [])
            self.assertEqual(rows[ident]["status"], "REQUIRES_REAL_KERNEL_INFRASTRUCTURE")
        for package in ("I28", "I29"):
            for i in range(1, 5):
                row = rows[f"{package}.D{i:02d}"]
                self.assertEqual(row["actual_tests"], [])
                self.assertEqual(row["status"], "OPTIONAL_RESEARCH_NOT_ADMITTED")
        changed = deepcopy(self.crosswalk); changed["rows"][0]["independent_acceptance"] = True
        with self.assertRaises(ValueError): s.check_controls(self.work, changed, self.methods)


if __name__ == "__main__":
    unittest.main()
