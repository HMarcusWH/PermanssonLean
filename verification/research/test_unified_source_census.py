"""Exact source and obligation identity controls for the unified candidate."""
from copy import deepcopy
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
import sys
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from verification.integrity.git_objects import GitRepo
from verification.research.unified_source_census import (
    AUTHORITY, BASE, HISTORICAL, PARENTS, SCOPE, TREE,
    check_inventory_rows, inventory_rows, portable_path, source_report,
    strict_load, validate_workorders, verify_baseline, verify_exact_methods,
    verify_historical_anchor, verify_protection, verify_root_imports,
)


# Both historical censuses must accept the pre-release merge of PR #164.
# Keep their original protected objects and decisions intact.
PRE_RELEASE = "80a093c892fbaca2f6f4e3fbd479c52ea95af561"


NATIVE_030 = "399623db9407083eb9edebc9df31f9c349efe479"
NATIVE_040 = "758658e4b9c16447a5e725fad387b921bf9d456b"


def check_native_transition(test, repo, head, manifest, verify):
    verify(repo, PRE_RELEASE, manifest)
    repo.run("merge-base", "--is-ancestor", PRE_RELEASE, NATIVE_030)
    repo.run("merge-base", "--is-ancestor", NATIVE_030, NATIVE_040)
    repo.run("merge-base", "--is-ancestor", NATIVE_040, head)
    with test.assertRaisesRegex(ValueError, r"protected source changed: \.github/workflows$"):
        verify(repo, head, manifest)

    # Bind the complete new subtrees, including the historical release
    # assets. Only V2 also guards the package metadata. Preserve every
    # other object, mode and type from the historical contract.
    transition = {
        ".github/workflows": "67b92e1496bb730b152ce7595ca2f7fae7738142",
        "release": "f23bba8c88d18442ebd03d7e9b0ad711e9907951",
    }
    package = "apps/permansson/application-successor/pyproject.toml"
    if package in manifest["protected"]:
        transition[package] = "6b51657fdd2174b6072005036ffc709d1939f1ae"
    old, released = repo.tree_entries(PRE_RELEASE), repo.tree_entries(NATIVE_030)
    baseline = repo.tree_entries(NATIVE_040)
    current = repo.tree_entries(head)
    test.assertLessEqual(transition.keys(), manifest["protected"].keys())
    for path, oid in manifest["protected"].items():
        with test.subTest(path=path):
            key = path.encode()
            expected = replace(old[key], oid=transition.get(path, oid))
            test.assertEqual(released[key], expected)
            if path == package:
                expected = replace(expected, oid="c528ac3f252f170def1b4815e8c6732250136d1d")
            test.assertEqual(baseline[key], expected)
            if path == package:
                expected = replace(expected, oid="b40d20c50b91eda7672dc8d9c5148ccdc906621b")
            test.assertEqual(current[key], expected)


class UnifiedSourceCensusTests(unittest.TestCase):
    def manifest(self):
        return strict_load((SCOPE / "baseline.v2.json").read_bytes())

    def workorders(self):
        return strict_load((SCOPE / "workorders.v2.json").read_bytes())

    def test_recovered_inputs_preserve_exact_original_bytes(self):
        for name, length, digest in (
            ("plan.v2.md", 99859, "ed76f10f9073840a1133a5bc4303f043bec3ae75a77ed80cfb1d41c108307102"),
            ("workorders.v2.json", 218474, "6db3a947a65659140fd33bcb63c772eaf668209bcd7119d409ba3ab1c4beb031"),
        ):
            with self.subTest(name=name):
                raw = (SCOPE / name).read_bytes()
                self.assertEqual(len(raw), length)
                self.assertEqual(sha256(raw).hexdigest(), digest)

    def test_baseline_and_protected_objects_match_canonical_repository(self):
        repo = GitRepo(ROOT)
        try:
            head = repo.run("rev-parse", "HEAD").decode().strip()
            manifest = self.manifest()
            self.assertEqual(len(verify_baseline(repo, manifest)), 2819)
            check_native_transition(self, repo, head, manifest, verify_protection)
            self.assertGreaterEqual(verify_root_imports(repo, head), 847)
        finally:
            repo.close()

    def test_stale_commit_or_synthetic_tree_rejected(self):
        for field, value in (("commit", "0" * 40), ("tree", "1" * 40),
                             ("parents", list(reversed(PARENTS)))):
            bad = self.manifest()
            bad[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "identity"):
                verify_baseline(None, bad)

    def test_deleted_protected_guard_rejected_before_git(self):
        bad = self.manifest()
        bad["protected"].pop("PermanssonLean")
        with self.assertRaisesRegex(ValueError, "protected path set"):
            verify_protection(None, BASE, bad)

    def test_changed_protected_object_rejected(self):
        manifest = self.manifest()
        def entries():
            return {
                name.encode(): types.SimpleNamespace(oid=oid, mode="100644", object_type="blob")
                for name, oid in manifest["protected"].items()
            }
        baseline, changed = entries(), entries()
        changed[b"PermanssonLean"] = types.SimpleNamespace(
            oid="0" * 40, mode="100644", object_type="blob")
        repo = types.SimpleNamespace(
            tree_entries=lambda head: baseline if head == BASE else changed,
            run=lambda *args: b"",
        )
        with self.assertRaisesRegex(ValueError, "protected source changed"):
            verify_protection(repo, "1" * 40, manifest)

    def test_historical_gate_rejects_enlarged_or_wrong_source(self):
        for label, (head, tree) in HISTORICAL.items():
            verify_historical_anchor(label, head, tree)
            for candidate, source_tree in (("0" * 40, tree), (head, "1" * 40)):
                with self.subTest(label=label), self.assertRaisesRegex(ValueError, "exact original"):
                    verify_historical_anchor(label, candidate, source_tree)
        with self.assertRaises(ValueError):
            verify_historical_anchor("successor", BASE, TREE)

    def test_same_test_count_different_method_rejected(self):
        expected = ["controls.A.test_source", "controls.A.test_type"]
        verify_exact_methods(expected, list(reversed(expected)))
        for discovered in (
            ["controls.A.test_source", "controls.A.test_count_only"],
            ["controls.A.test_source"],
            [expected[0], expected[0]],
        ):
            with self.subTest(discovered=discovered), self.assertRaises(ValueError):
                verify_exact_methods(expected, discovered)

    def test_duplicate_keys_and_invalid_paths_rejected(self):
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            strict_load(b'{"commit":"one","commit":"two"}')
        for raw in (b'{"x":NaN}', b'{"x":Infinity}', b'{"x":-Infinity}'):
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                strict_load(raw)
        for path in ("/root", "../root", "a//b", "a/./b", "C:/file", "a\\b", ""):
            with self.subTest(path=path), self.assertRaises(ValueError):
                portable_path(path)

    def test_complete_inventory_cannot_hide_duplicate_or_wrong_mode(self):
        row = dict(path="file.py", mode="100644", type="blob", sha="a" * 40)
        check_inventory_rows([row])
        for rows in ([row, row], [{**row, "sha": "latest"}],
                     [{**row, "mode": "160000"}],
                     [{**row, "path": "../file.py"}]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                check_inventory_rows(rows)

    def test_obligations_are_complete_and_dependency_order_is_acyclic(self):
        result = validate_workorders(self.workorders())
        self.assertEqual(result, dict(packages=31, mandatory=28, research_gated=3,
                                      planned_controls=186, proposed_paths=159))

    def test_unknown_control_same_count_does_not_pass(self):
        plan = self.workorders()
        plan["work_packages"][0]["mandatory_discriminators"][0]["id"] = "I00.D99"
        with self.assertRaisesRegex(ValueError, "discriminator"):
            validate_workorders(plan)

    def test_cycle_and_optional_dependency_rejected(self):
        for ident in ("I01", "I28"):
            plan = self.workorders()
            plan["work_packages"][0]["depends_on"] = [ident]
            with self.subTest(ident=ident), self.assertRaises(ValueError):
                validate_workorders(plan)

    def test_source_presence_cannot_become_execution_or_acceptance(self):
        # Even a successfully verified census has no execution/review authority.
        for value in AUTHORITY.values():
            self.assertIs(value, False)
        from verification.integrity.ci_context import CheckContext
        ctx = CheckContext("HMarcusWH/PermanssonLean", "0" * 40, BASE, TREE, "local")
        repo = types.SimpleNamespace(run=lambda *args: b"")
        with patch("verification.research.unified_source_census.capture_context", return_value=ctx), \
             patch("verification.research.unified_source_census.verify_baseline"), \
             patch("verification.research.unified_source_census.verify_protection"), \
             patch("verification.research.unified_source_census.verify_root_imports", return_value=847):
            report = source_report(repo, BASE, TREE, self.manifest(), self.workorders())
        self.assertEqual(report["authority"], AUTHORITY)
        self.assertEqual(report["historical_execution"], "NOT_PERFORMED_BY_THIS_CENSUS")

    def test_same_count_missing_import_rejected(self):
        class Repo:
            def tree(self, _head):
                entry = lambda oid: types.SimpleNamespace(oid=oid, object_type="blob")
                return {b"PermanssonResearch.lean": entry("r"),
                        b"PermanssonResearch/A.lean": entry("a"),
                        b"PermanssonResearch/B.lean": entry("b")}
            def blob(self, _oid):
                return b"import PermanssonResearch.A\nimport PermanssonResearch.Wrong\n"
        with self.assertRaisesRegex(ValueError, "exact research import coverage"):
            verify_root_imports(Repo(), BASE)


if __name__ == "__main__":
    unittest.main()
