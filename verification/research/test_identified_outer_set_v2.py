"""Exact affine outer-set certificates on declared bounded real polytopes."""
import copy
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))

from permansson_app.engines.lp_types import parse_lp
from permansson_app.errors import AppError
from permansson_app.identification.outer_set_v2 import (
    FORMAT, check, emit_source, verify_receipt,
)
from permansson_app.receipts.lp import OPTIMAL


def certificate(model, sense, primal, dual, value):
    problem = copy.deepcopy(model)
    problem["objective"]["sense"] = sense
    return {"format": OPTIMAL, "model_semantic_identity": parse_lp(problem).semantic_id(),
            "primal": primal, "dual": dual, "objective_value": value}


def interval_fixture():
    model = {
        "format": "Permansson.App.ExactLP.v1",
        "variables": ["x"],
        "objective": {"sense": "maximize", "coefficients": {"x": "2"}},
        "bounds": {"x": {"lower": "-2", "upper": "3"}},
        "constraints": [],
    }
    return {
        "format": FORMAT, "model": model, "effect_offset": "1",
        "certificates": {
            "lower": certificate(model, "minimize", ["-2"], ["0"], "-4"),
            "upper": certificate(model, "maximize", ["3"], ["2"], "6"),
        },
    }


def triangle_fixture():
    model = {
        "format": "Permansson.App.ExactLP.v1",
        "variables": ["x", "y"],
        "objective": {"sense": "maximize", "coefficients": {"x": "1", "y": "2"}},
        "bounds": {v: {"lower": "0", "upper": "1"} for v in ("x", "y")},
        "constraints": [
            {"id": "total", "coefficients": {"x": "1", "y": "1"},
             "relation": "<=", "rhs": "1"},
        ],
    }
    return {
        "format": FORMAT, "model": model, "effect_offset": "0",
        "certificates": {
            "lower": certificate(model, "minimize", ["0", "0"], ["0", "0", "0"], "0"),
            "upper": certificate(model, "maximize", ["0", "1"], ["2", "0", "0"], "2"),
        },
    }


class IdentifiedOuterSetTests(unittest.TestCase):
    def test_signed_box_and_original_affine_offset(self):
        request = interval_fixture()
        receipt = check(request)
        self.assertEqual((receipt["signed_lower"], receipt["signed_upper"]), ("-3", "7"))
        self.assertEqual(receipt["lower_witness"], ["-2"])
        self.assertEqual(receipt["upper_witness"], ["3"])
        self.assertEqual(receipt["direction_in_outer_domain"], "UNRESOLVED")
        self.assertEqual(receipt["uniform_absolute_lower_bound"], "0")
        self.assertTrue(verify_receipt(request, receipt))

    def test_triangle_certificate_covers_full_linear_domain(self):
        receipt = check(triangle_fixture())
        self.assertEqual((receipt["signed_lower"], receipt["signed_upper"]), ("0", "2"))
        self.assertEqual(receipt["normalized_row_labels"], ["total:le", "bound:x", "bound:y"])
        self.assertEqual(receipt["coordinate_dimension"], 2)
        self.assertEqual(receipt["scope"], "ALL_REAL_POINTS_IN_DECLARED_BOUNDED_AFFINE_POLYTOPE")
        self.assertTrue(receipt["outer_domain_nonempty"])

    def test_empty_domain_cannot_supply_a_primal_witness(self):
        request = interval_fixture()
        request["model"]["constraints"] = [
            {"id": "impossible", "coefficients": {"x": "1"}, "relation": "<=", "rhs": "-3"}
        ]
        for side, sense, point, value in (
            ("lower", "minimize", ["-2"], "-4"), ("upper", "maximize", ["3"], "6"),
        ):
            request["certificates"][side] = certificate(
                request["model"], sense, point, ["0", "0"], value)
        with self.assertRaises(AppError):
            check(request)

    def test_grid_membership_does_not_replace_certificates(self):
        request = interval_fixture()
        request["samples"] = [["-2"], ["3"]]
        with self.assertRaises(AppError):
            check(request)
        request = interval_fixture()
        request["certificates"] = {"grid_min": "-3", "grid_max": "7"}
        with self.assertRaises(AppError):
            check(request)

    def test_nonlinear_effect_is_rejected(self):
        request = interval_fixture()
        request["model"]["objective"]["quadratic"] = [["1"]]
        with self.assertRaises(AppError):
            check(request)

    def test_opposite_signs_do_not_produce_absolute_or_directional_certainty(self):
        receipt = check(interval_fixture())
        self.assertEqual(receipt["uniform_absolute_lower_bound"], "0")
        self.assertEqual(receipt["direction_in_outer_domain"], "UNRESOLVED")
        forged = copy.deepcopy(receipt)
        forged["uniform_absolute_lower_bound"] = "3"
        self.assertFalse(verify_receipt(interval_fixture(), forged))

    def test_positive_and_negative_uniform_bounds(self):
        positive = interval_fixture()
        positive["effect_offset"] = "5"
        receipt = check(positive)
        self.assertEqual((receipt["signed_lower"], receipt["signed_upper"]), ("1", "11"))
        self.assertEqual(receipt["direction_in_outer_domain"], "POSITIVE")
        self.assertEqual(receipt["uniform_absolute_lower_bound"], "1")
        negative = interval_fixture()
        negative["effect_offset"] = "-7"
        receipt = check(negative)
        self.assertEqual((receipt["signed_lower"], receipt["signed_upper"]), ("-11", "-1"))
        self.assertEqual(receipt["direction_in_outer_domain"], "NEGATIVE")
        self.assertEqual(receipt["uniform_absolute_lower_bound"], "1")

    def test_compatible_inclusion_and_coverage_are_not_self_declared(self):
        receipt = check(interval_fixture())
        self.assertEqual(receipt["authority"]["compatible_set_inclusion"], "NOT_ESTABLISHED")
        self.assertEqual(receipt["authority"]["statistical_coverage"], "NOT_ESTABLISHED")
        self.assertEqual(receipt["authority"]["empirical_identification"], "NOT_IDENTIFIED")
        request = interval_fixture()
        request["compatible_set_inclusion"] = True
        with self.assertRaises(AppError):
            check(request)

    def test_nonzero_duality_gap_is_rejected(self):
        request = triangle_fixture()
        # This is dual feasible, but its objective bound is 3, not attained 2.
        request["certificates"]["upper"]["dual"] = ["3", "0", "0"]
        with self.assertRaises(AppError):
            check(request)

    def test_omitted_dual_constraint_cannot_pass(self):
        request = triangle_fixture()
        request["certificates"]["upper"]["dual"] = ["1", "0", "0"]
        with self.assertRaises(AppError):
            check(request)

    def test_missing_or_changed_constraint_is_source_mismatch(self):
        for mutation in ("omit", "rhs", "relation"):
            request = triangle_fixture()
            if mutation == "omit":
                request["model"]["constraints"] = []
            elif mutation == "rhs":
                request["model"]["constraints"][0]["rhs"] = "2"
            else:
                request["model"]["constraints"][0]["relation"] = ">="
            with self.assertRaises(AppError):
                check(request)

    def test_same_objective_different_coordinate_order_is_rejected(self):
        request = triangle_fixture()
        request["model"]["variables"] = ["y", "x"]
        with self.assertRaises(AppError):
            check(request)

    def test_original_coordinate_primal_must_satisfy_shift(self):
        request = interval_fixture()
        request["certificates"]["upper"]["primal"] = ["5"]
        with self.assertRaises(AppError):
            check(request)

    def test_upper_bounds_are_required_for_every_coordinate(self):
        request = interval_fixture()
        request["model"]["bounds"]["x"]["upper"] = None
        with self.assertRaises(AppError):
            check(request)

    def test_point_domain_is_nonempty_and_can_have_positive_effect(self):
        request = interval_fixture()
        request["model"]["bounds"]["x"] = {"lower": "0", "upper": "0"}
        request["certificates"] = {
            "lower": certificate(request["model"], "minimize", ["0"], ["0"], "0"),
            "upper": certificate(request["model"], "maximize", ["0"], ["2"], "0"),
        }
        receipt = check(request)
        self.assertEqual((receipt["signed_lower"], receipt["signed_upper"]), ("1", "1"))
        self.assertTrue(receipt["outer_domain_nonempty"])

    def test_canonical_wire_and_finite_precision(self):
        request = interval_fixture()
        request["model"]["objective"]["coefficients"]["x"] = "4/2"
        with self.assertRaises(AppError):
            check(request)
        request = interval_fixture()
        request["certificates"]["upper"]["dual"] = [str(1 << 2048)]
        with self.assertRaises(AppError):
            check(request)
        request = interval_fixture()
        request["certificates"]["upper"]["primal"] = [True]
        with self.assertRaises(AppError):
            check(request)

    def test_forged_receipt_or_proof_authority_is_rejected(self):
        request = interval_fixture()
        good = check(request)
        for field, value in (
            ("signed_lower", "0"), ("signed_upper", "100"),
            ("outer_domain_nonempty", 1), ("request_sha256", "0" * 64),
        ):
            forged = copy.deepcopy(good)
            forged[field] = value
            self.assertFalse(verify_receipt(request, forged))
        forged = copy.deepcopy(good)
        forged["authority"]["lean_status"] = "COMPILED"
        self.assertFalse(verify_receipt(request, forged))

    def test_literal_source_binds_complete_rational_model_and_certificates(self):
        request = triangle_fixture()
        receipt = check(request)
        source, metadata = emit_source(request, receipt)
        self.assertIn(receipt["request_sha256"], source)
        self.assertIn("def matrix : Fin 3 → Fin 2 → ℚ", source)
        self.assertIn("∀ x : Fin 2 → ℝ, OuterDomain", source)
        self.assertIn("certified_outer_bounds matrix rhs coefficients", source)
        self.assertIn("theorem lower_dual", source)
        self.assertIn("theorem upper_gap", source)
        self.assertNotIn("sorry", source)
        self.assertEqual(metadata["compiler_status"], "NOT_EXECUTED")
        self.assertEqual(metadata["compatible_set_inclusion"], "NOT_ESTABLISHED")

    def test_literal_source_refuses_receipt_substitution(self):
        request = interval_fixture()
        receipt = check(request)
        receipt["upper_witness"] = ["2"]
        with self.assertRaises(AppError):
            emit_source(request, receipt)


if __name__ == "__main__":
    unittest.main()
