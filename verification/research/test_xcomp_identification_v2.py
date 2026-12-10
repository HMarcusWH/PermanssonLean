"""I10 finite model/law, quotient and coverage discriminators."""
from copy import deepcopy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
sys.path.insert(0, str(APP))
from permansson_app.federation.identification_assurance_v2 import (
    REQUEST, LAW_TIME, LAW_UNIT, compute, verify, partition)
from permansson_app.federation.typed_exchange_v2 import OBJECT


def sample(exact=True, scale=1):
    subject = json.loads((APP / "permansson_app/data/examples/identified_set_candidate.json").read_bytes())
    if exact:
        subject["data"] = {"kind": "exact_law", "rows": {"registered": {"a": "1/2", "b": "1/2"}}}
        subject["freeze"] = None
    population = {"registered": {"format": OBJECT, "kind": "count_measure", "labels": ["a", "b"],
                                 "atoms": [["a", str(scale)], ["b", str(scale)]],
                                 "unit": LAW_UNIT, "time": LAW_TIME}} if exact else None
    return {"format": REQUEST, "subject": subject, "population_laws": population,
            "coarsening": None, "quotient": partition(subject)}


class IdentificationAssuranceV2Tests(unittest.TestCase):
    def test_i10_d01_same_observation_law_does_not_identify_effect(self):
        result = compute(sample())
        self.assertEqual(result["population_compatible_models"], ["first", "second"])
        self.assertEqual(result["finite_partition"]["classes"], [["first", "second"]])
        self.assertIsNotNone(result["represented_law_fibers"][0]["nonidentification_witness"])
        self.assertTrue(verify(sample(), result))
        for invalid in (None, [], "", 0, False, {}):
            with self.subTest(receipt=invalid):
                self.assertFalse(verify(sample(), invalid))

    def test_i10_d02_count_scaling_preserves_the_represented_fiber(self):
        one, nine = compute(sample(scale=1)), compute(sample(scale=9))
        self.assertNotEqual(one["request_sha256"], nine["request_sha256"])
        for key in ("finite_partition", "represented_law_fibers", "population_target", "accepted_bounds"):
            self.assertEqual(one[key], nine[key])
        wrong = sample()
        wrong["population_laws"]["registered"]["atoms"][0][1] = "2"
        with self.assertRaises(ValueError):
            compute(wrong)

    def test_i10_d03_primitive_quotient_premises_are_not_silently_supplied(self):
        request = sample()
        result = compute(request)
        self.assertEqual(result["finite_partition"]["primitive_quotient_soundness"], "NOT_DISCHARGED")
        request["quotient"] = {"kind": "primitive_lean_quotient", "classes": [["first", "second"]]}
        with self.assertRaises(ValueError):
            compute(request)
        request = sample()
        request["quotient"]["classes"] = [["first"]]
        with self.assertRaises(ValueError):
            compute(request)
        result["finite_partition"]["orbit_exactness"] = "DISCHARGED"
        self.assertFalse(verify(sample(), result))

    def test_i10_d04_finite_samples_do_not_establish_exhaustiveness(self):
        request = sample(exact=False)
        result = compute(request)
        self.assertIsNone(result["population_compatible_models"])
        self.assertIsNone(result["population_target"])
        self.assertEqual(result["evidence_scope"]["model_exhaustiveness"], "DECLARED_FAMILY_ONLY")
        self.assertFalse(result["authority"]["scientific_exhaustiveness"])
        self.assertEqual(result["evidence_scope"]["posterior"], "NOT_A_POSTERIOR")
        request["population_laws"] = sample()["population_laws"]
        with self.assertRaises(ValueError):
            compute(request)

    def test_i10_d05_opposite_signs_with_positive_gap_have_no_direction(self):
        result = compute(sample())
        bounds = result["accepted_bounds"]
        self.assertEqual(bounds["count"], 4)
        self.assertEqual(bounds["uniform_absolute_gap"], "1")
        self.assertEqual(bounds["signs"], [-1, 1])
        self.assertEqual(bounds["direction"], "NO_UNIFORM_DIRECTION")
        self.assertEqual(result["complete_domain"]["starts"], ["initial", "later"])

    def test_i10_d06_empty_fiber_has_no_extrema_or_positive_gap(self):
        request = sample()
        request["subject"]["data"]["rows"]["registered"] = {"a": "1", "b": "0"}
        request["population_laws"]["registered"]["atoms"] = [["a", "1"], ["b", "0"]]
        result = compute(request)
        self.assertEqual(result["population_compatible_models"], [])
        self.assertEqual(result["accepted_bounds"]["status"], "EMPTY")
        self.assertIsNone(result["accepted_bounds"]["uniform_absolute_gap"])
        self.assertIsNone(result["accepted_bounds"]["minimum_witness"])

    def test_i10_d07_postselection_cannot_claim_prospective_coverage(self):
        request = sample(exact=False)
        prospective = compute(request)
        self.assertEqual(prospective["evidence_scope"]["coverage"]["claim"], "CONDITIONAL_ON_ACTUAL_REGISTERED_COUNT_LAWS")
        self.assertEqual(prospective["evidence_scope"]["coverage"]["actual_sampling_law"], "NOT_ESTABLISHED")
        request["subject"]["freeze"]["frozen_at"] = "2026-02-01T00:00:00+00:00"
        result = compute(request)
        self.assertEqual(result["evidence_scope"]["coverage"]["claim"], "NOT_CLAIMED")
        self.assertFalse(verify(request, prospective))
        request["coarsening"] = {"target": ["all"], "mapping": {"a": "all", "b": "all"}}
        with self.assertRaises(ValueError):
            compute(request)

    def test_typed_common_coarsening_enlarges_compatible_family(self):
        request = sample()
        request["subject"]["data"]["rows"]["registered"] = {"a": "1", "b": "0"}
        request["population_laws"]["registered"]["atoms"] = [["a", "1"], ["b", "0"]]
        request["coarsening"] = {"target": ["all"], "mapping": {"a": "all", "b": "all"}}
        result = compute(request)
        self.assertEqual(result["population_compatible_models"], [])
        self.assertEqual(result["coarsening"]["compatible_models"], ["first", "second"])
        request["coarsening"]["mapping"].pop("b")
        with self.assertRaises(ValueError):
            compute(request)

    def test_missing_transported_start_cannot_reuse_fiber_evidence(self):
        request = sample()
        result = compute(request)
        request["subject"]["design"]["starts"].remove("later")
        for model in request["subject"]["design"]["models"].values():
            del model["prior"]["later"]
        self.assertFalse(verify(request, result))
        self.assertEqual(compute(request)["accepted_bounds"]["count"], 2)

    def test_literal_public_type_crosswalk_preserves_integer_and_quotient_scope(self):
        value = json.loads((ROOT / "research/post_v201/compatibility/identification_assurance.v2.json").read_bytes())
        headers = {e["declaration"]: e["declaration_header"] for e in value["entries"]}
        m01 = headers["FFBBP.StructuralFoundations.m01_observationLawFactorization"]
        self.assertIn("observationClass O a = observationClass O b", m01)
        integer = next(header for name, header in headers.items() if name.endswith(".twoCompatibleIff"))
        self.assertIn("Int", integer)
        self.assertEqual(len(headers), 14)
        self.assertTrue(all(e["kernel_type"] is None for e in value["entries"]))


if __name__ == "__main__":
    unittest.main()
