"""Complete finite-family/source correspondence and explicit statistical premises."""
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from importlib.resources import files
import json
from pathlib import Path
import sys
import unittest

APP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(APP / "src"))
from permansson_app.composition_v2.identified_set import compute, verify_evidence
from permansson_app.identification.checker import design_digest
from permansson_app.proof.identified_set_v2 import emit_source


def example(exact=True):
    value = json.loads(files("permansson_app").joinpath("data/examples/identified_set_candidate.json").read_bytes())
    if exact:
        value["data"] = {"kind": "exact_law", "rows": {"registered": {"a": "1/2", "b": "1/2"}}}
        value["freeze"] = None
    return value


class IdentifiedSetReceivingV2Tests(unittest.TestCase):
    def test_complete_cartesian_model_start_table_and_opposite_signs(self):
        request = example()
        receipt = compute(request)
        self.assertTrue(verify_evidence(request, receipt))
        for invalid in (None, [], "", 0, False, {}):
            with self.subTest(receipt=invalid):
                self.assertFalse(verify_evidence(request, invalid))
        self.assertEqual(receipt["numeric"]["comparison_count"], 4)
        self.assertEqual(receipt["model_ids"], ["first", "second"])
        self.assertEqual(receipt["starts"], ["initial", "later"])
        bounds = receipt["numeric"]["bounds"]
        self.assertEqual((bounds["signed_lower"], bounds["signed_upper"], bounds["min_absolute"]), ("-1", "1", "1"))
        self.assertEqual(bounds["signs"], [-1, 1])
        self.assertTrue(verify_evidence(request, receipt))
        self.assertFalse(any(receipt["authority"].values()))

    def test_missing_model_or_start_cannot_reuse_literal_evidence(self):
        request = example()
        receipt = compute(request)
        del request["design"]["models"]["second"]
        self.assertFalse(verify_evidence(request, receipt))
        request = example()
        request["design"]["starts"].remove("later")
        for model in request["design"]["models"].values():
            del model["prior"]["later"]
        self.assertFalse(verify_evidence(request, receipt))
        request = example()
        del request["design"]["models"]["first"]["prior"]["later"]
        with self.assertRaises(ValueError):
            compute(request)

    def test_empty_compatible_family_has_no_fabricated_extrema(self):
        request = example()
        request["data"]["rows"]["registered"] = {"a": "1", "b": "0"}
        receipt = compute(request)
        self.assertEqual(receipt["numeric"]["accepted_models"], [])
        self.assertIsNone(receipt["numeric"]["bounds"])
        self.assertIsNone(receipt["absolute_minimum_witness"])
        source, metadata = emit_source(request, receipt)
        self.assertIn("theorem empty_compatible_set", source)
        self.assertNotIn("theorem actual_bounds", source)
        self.assertEqual(metadata["compiler_status"], "NOT_EXECUTED")

    def test_zero_effect_has_literal_model_start_witness(self):
        request = example()
        for model in request["design"]["models"].values():
            model["reward"] = dict.fromkeys(model["states"], "0")
        receipt = compute(request)
        self.assertEqual(receipt["numeric"]["bounds"]["min_absolute"], "0")
        self.assertIsNotNone(receipt["numeric"]["bounds"]["zero_witness"])
        source, _ = emit_source(request, receipt)
        self.assertIn("theorem zero_witness", source)

    def test_arbitrarily_small_positive_gap_is_not_rounded_to_zero(self):
        request = example()
        small = "1/" + str(10**80)
        for model in request["design"]["models"].values():
            for state, reward in model["reward"].items():
                model["reward"][state] = small if Fraction(reward) else "0"
        receipt = compute(request)
        self.assertEqual(receipt["numeric"]["bounds"]["min_absolute"], small)
        self.assertIsNone(receipt["numeric"]["bounds"]["zero_witness"])
        source, _ = emit_source(request, receipt)
        self.assertIn(str(10**80), source)

    def test_actual_hidden_rows_sensor_and_initial_prior_bind_source(self):
        request = example()
        receipt = compute(request)
        source, metadata = emit_source(request, receipt)
        self.assertIn("prior :=", source)
        self.assertIn("transition :=", source)
        self.assertIn("sensor :=", source)
        self.assertIn("Valid (models m)", source)
        self.assertIn("theorem actual_observations", source)
        self.assertIn("observationRow", source)
        self.assertIn("theorem actual_bounds", source)
        self.assertIn("actualEffect", source)
        self.assertEqual(metadata["source_sha256"], sha256(source.encode()).hexdigest())
        changed = deepcopy(request)
        changed["design"]["models"]["first"]["sensor"]["switch"]["left"] = {"a": "1", "b": "0"}
        # This unmeasured row leaves the numeric bounds unchanged but is still
        # a different literal model and receiving theorem subject.
        self.assertEqual(compute(changed)["numeric"], receipt["numeric"])
        with self.assertRaises(ValueError):
            emit_source(changed, receipt)

    def test_coverage_retains_actual_count_law_and_freeze_authentication(self):
        request = example(exact=False)
        receipt = compute(request)
        self.assertEqual(receipt["coverage"]["claim"], "CONDITIONAL_ON_ACTUAL_REGISTERED_COUNT_LAWS")
        self.assertEqual(receipt["coverage"]["actual_sampling_law"], "NOT_ESTABLISHED")
        self.assertEqual(receipt["coverage"]["freeze_authentication"], "NOT_ESTABLISHED")
        self.assertEqual(receipt["coverage"]["posterior"], "NOT_A_POSTERIOR")
        source, metadata = emit_source(request, receipt)
        self.assertIn("(atomLaw :", source)
        self.assertIn("categorical_exclusion_le", source)
        self.assertIn("theorem conditional_literal_coverage", source)
        self.assertIn("¬ CountCompatible (models truth)", source)
        self.assertIn("rational_count_exclusion_le", source)
        self.assertIn("(truth : Fin 2)", source)
        self.assertEqual(metadata["coverage_premise"], "ACTUAL_REGISTERED_COUNT_LAWS_REQUIRED")
        self.assertEqual(metadata["empirical_model_membership"], "NOT_ESTABLISHED")

    def test_wrong_sample_size_and_dependent_design_are_rejected(self):
        request = example(exact=False)
        request["data"]["rows"]["registered"]["a"] += 1
        with self.assertRaises(ValueError):
            compute(request)
        request = example(exact=False)
        request["data"]["sampling_design"] = "dependent_categorical_samples"
        with self.assertRaises(ValueError):
            compute(request)

    def test_after_known_freeze_is_descriptive_without_coverage_source(self):
        request = example(exact=False)
        request["freeze"]["frozen_at"] = "2026-02-01T00:00:00+00:00"
        receipt = compute(request)
        self.assertEqual(receipt["numeric"]["evidence"], "retrospective_descriptive_only")
        self.assertEqual(receipt["coverage"]["claim"], "NOT_CLAIMED")
        source, metadata = emit_source(request, receipt)
        self.assertNotIn("theorem conditional_coverage", source)
        self.assertEqual(metadata["coverage_premise"], "NOT_REQUESTED")

    def test_changed_table_or_causal_authority_rejected(self):
        request = example()
        receipt = compute(request)
        changed = deepcopy(receipt)
        changed["table"][0]["effects"]["initial"] = "0"
        self.assertFalse(verify_evidence(request, changed))
        for field in receipt["authority"]:
            changed = deepcopy(receipt)
            changed["authority"][field] = True
            self.assertFalse(verify_evidence(request, changed))
        changed = deepcopy(receipt)
        changed["coverage"]["claim"] = "CAUSAL_IDENTIFICATION"
        self.assertFalse(verify_evidence(request, changed))

    def test_receiving_sample_capacity_is_explicit(self):
        request = example(exact=False)
        request["design"]["rows"]["registered"]["n"] = 200
        request["data"]["rows"]["registered"] = {"a": 100, "b": 100}
        request["freeze"]["design_sha256"] = design_digest(request["design"])
        receipt = compute(request)
        with self.assertRaisesRegex(ValueError, "128"):
            emit_source(request, receipt)


if __name__ == "__main__":
    unittest.main()
