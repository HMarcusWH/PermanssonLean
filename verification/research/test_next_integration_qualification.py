"""Fresh compilation and scope evidence cannot be replaced by a passing label."""
import contextlib
import io
import sys
import types
import unittest
from unittest.mock import patch

from assurance_qualification import run_tests
from next_integration_inventory import verify_context
from next_integration_qualification import check_records, type_digests
from verification.integrity.ci_context import CheckContext


class QualificationTests(unittest.TestCase):
    def test_missing_discovered_test(self):
        with self.assertRaisesRegex(ValueError, "test identities"):
            run_tests(["absent_implementation.absent_test"])

    def test_skipped_xfail_missing_mandatory_test(self):
        module = types.ModuleType("qualification_test_target")

        class Required(unittest.TestCase):
            @unittest.skip("mandatory control intentionally skipped")
            def test_skipped(self):
                pass

            @unittest.expectedFailure
            def test_expected_failure(self):
                self.fail("mandatory control unexpectedly failed")

        Required.__module__ = module.__name__
        Required.__qualname__ = "Required"
        module.Required = Required
        with patch.dict(sys.modules, {module.__name__: module}), contextlib.redirect_stderr(io.StringIO()):
            for method in ("test_skipped", "test_expected_failure"):
                with self.subTest(method=method), self.assertRaisesRegex(ValueError, "did not all pass"):
                    run_tests([f"{module.__name__}.Required.{method}"])

    def test_stale_synthetic_commit(self):
        ctx = CheckContext("HMarcusWH/PermanssonLean", "0"*40, "1"*40, "2"*40, "pull_request")
        with self.assertRaisesRegex(ValueError, "moved"):
            verify_context(ctx, "3"*40, "2"*40)

    def test_source_drift_after_qualification(self):
        ctx = CheckContext("HMarcusWH/PermanssonLean", "0"*40, "1"*40, "2"*40, "local")
        with self.assertRaisesRegex(ValueError, "source tree"):
            verify_context(ctx, "1"*40, "3"*40)

    def test_wrong_proof_type(self):
        module = "PermanssonResearch.Composition.EquilibriumSurvivalPort"
        row = dict(module=module, theorem="X.example", axioms=[], universes="[]", type="True")
        frozen = type_digests([row])
        check_records([row], [module], frozen)
        for changes in (dict(type="False"), dict(type=""), dict(universes="[u]"), dict(axioms=["sorryAx"])):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                check_records([{**row, **changes}], [module], frozen)

    def test_unresolved_provider_type(self):
        with self.assertRaisesRegex(ValueError, "no elaborated theorem"):
            check_records([], ["PermanssonResearch.MissingProvider"])

    def test_compiler_infrastructure_failure_mislabeled_semantic_rejection(self):
        from application_bridge_replay import assert_semantic_rejection
        reference = "theorem witness : 1 = 1 := by\n  decide\n"
        mutated = reference.replace("1 = 1", "1 = 2")
        with (patch("application_bridge_replay.compile_source", return_value=(1, "unknown module")),
              self.assertRaisesRegex(AssertionError, "unrelated compiler failure")):
            assert_semantic_rejection(self, reference, mutated, "witness", "Probe.lean")
