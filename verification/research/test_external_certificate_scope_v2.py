"""Independent external candidate checks; no mock result claims a provider ran."""
from copy import deepcopy
from importlib.resources import files
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))

from verification.research.locked_test_environment import run_in_locked_environment

from permansson_app.errors import AppError
from permansson_app.federation import encabulator_candidate_v2 as check
from permansson_app.federation.worker_supervisor_v2 import execution_failure


def interval(sense="maximize", lower="-1", upper="2", rows=None):
    return {"format": "Permansson.App.ExactLP.v1", "variables": ["x"],
            "objective": {"sense": sense, "coefficients": {"x": "1"}},
            "bounds": {"x": {"lower": lower, "upper": upper}}, "constraints": rows or []}


class ExternalCertificateScopeV2Tests(unittest.TestCase):
    def test_I06_D01_expanded_variables_are_bounded_after_slack_addition(self):
        names = ["x" + str(i) for i in range(6)]
        coefficients = dict.fromkeys(names, "0")
        original = {"format": "Permansson.App.ExactLP.v1", "variables": names,
                    "objective": {"sense": "maximize", "coefficients": coefficients},
                    "bounds": {name: {"lower": "0", "upper": None} for name in names},
                    "constraints": [{"id": "r" + str(i), "relation": "=", "coefficients": coefficients,
                                     "rhs": "0"} for i in range(10)]}
        with self.assertRaisesRegex(AppError, "24"):
            check.standard_form(original)
        original["constraints"].pop()
        self.assertEqual(len(check.standard_form(original)["columns"]), 24)

    def test_original_max_min_and_affine_offset_are_independently_checked(self):
        for sense, point, dual, value in (("maximize", ["3", "0"], ["-1"], "2"),
                                         ("minimize", ["0", "3"], ["0"], "-1")):
            original = interval(sense)
            result = check.reflect_lp(original, check.standard_form(original),
                                      {"kind": "optimal", "primal": point, "dual": dual})
            self.assertEqual(result["legacy_receipt"]["objective_value"], value)
            self.assertEqual(result["receiver_check"]["proof_status"], "NOT_EXECUTED")

    def test_I06_D02_equal_objective_or_reordered_model_is_not_the_same_LP(self):
        original, foreign = interval(), interval(lower="0")
        witness = {"kind": "optimal", "primal": ["2", "0"], "dual": ["-1"]}
        self.assertEqual(check.reflect_lp(foreign, check.standard_form(foreign), witness)
                         ["legacy_receipt"]["objective_value"], "2")
        with self.assertRaises(AppError):
            check.reflect_lp(original, check.standard_form(foreign), witness)
        mapped = check.standard_form(original)
        mapped["columns"].reverse()
        with self.assertRaises(AppError):
            check.reflect_lp(original, mapped, witness)

    def test_I06_D03_slack_sign_offset_and_omitted_constraint(self):
        original, witness = interval(), {"kind": "optimal", "primal": ["3", "0"], "dual": ["-1"]}
        for wrong in ({**witness, "primal": ["3", "1"]}, {**witness, "dual": ["1"]},
                      {**witness, "primal": ["2", "0"]}):
            with self.assertRaises(AppError):
                check.reflect_lp(original, check.standard_form(original), wrong)
        for key in ("constraints", "rhs", "objective"):
            mapped = check.standard_form(original)
            mapped["problem"][key] = []
            with self.assertRaises(AppError):
                check.reflect_lp(original, mapped, witness)

    def test_I06_D04_false_Farkas_and_nonimproving_ray(self):
        original = interval(lower="0", upper=None, rows=[{
            "id": "impossible", "relation": "<=", "coefficients": {"x": "1"}, "rhs": "-1"}])
        self.assertEqual(check.reflect_lp(original, check.standard_form(original),
                                         {"kind": "infeasible", "dual": ["1"]})["status"],
                         "INFEASIBILITY_VERIFIED")
        for multiplier in ("0", "-1"):
            with self.assertRaises(AppError):
                check.reflect_lp(original, check.standard_form(original),
                                 {"kind": "infeasible", "dual": [multiplier]})
        unbounded = interval(lower="0", upper=None, rows=[{
            "id": "lower", "relation": ">=", "coefficients": {"x": "1"}, "rhs": "0"}])
        witness = {"kind": "unbounded", "primal": ["0", "0"], "ray": ["1", "1"]}
        checked = check.reflect_lp(unbounded, check.standard_form(unbounded), witness)
        self.assertEqual(checked["unbounded_certificate"]["objective_direction"], "1")
        self.assertIsNone(checked["legacy_receipt"])
        for ray in (["0", "0"], ["1", "0"], ["-1", "-1"]):
            with self.assertRaises(AppError):
                check.reflect_lp(unbounded, check.standard_form(unbounded), {**witness, "ray": ray})

    def test_I06_D05_overflow_or_timeout_never_means_infeasible(self):
        request = {"format": check.REQUEST, "operation": "matrix_product", "profile": "i64",
                   "left": [[str(2**63 - 1)]], "right": [["2"]]}
        with self.assertRaises(AppError):
            check.check_candidate(request, {"matrix": [[str(2 * (2**63 - 1))]]})
        for code, reason in ((1, "Overflow"), (-9, "Timeout"), (137, "Memory pressure")):
            result = execution_failure(code, reason)
            self.assertIsNone(result["infeasible"])
            self.assertIsNone(result["mathematical_result"])
            self.assertFalse(result["certificate_accepted"])

    def test_I06_D06_Gram_coordinates_mask_norm_and_zero_gap(self):
        request = {"format": check.REQUEST, "operation": "signed_gram", "labels": ["a", "b", "c"],
                   "left": ["1", "0", "99"], "right": ["1", "1", "-99"],
                   "coefficient": "2", "mask": [True, True, False], "norm": "euclidean_squared"}
        mapped = check.prepare_request(request)
        candidate = {key: mapped[key] for key in ("goal", "selected_labels", "mask", "norm")}
        result = check.check_candidate(request, candidate)
        self.assertEqual(result["result"]["original_witness"], ["0", "1", "0"])
        self.assertEqual(result["result"]["original_quadratic_value"], "-2")
        for field, value in (("mask", [True, False, True]), ("norm", "supremum"),
                             ("mask", [1, 1, 0]),
                             ("selected_labels", ["b", "a"]), ("goal", {})):
            with self.assertRaises(AppError):
                check.check_candidate(request, {**candidate, field: value})
        zero_gap = {**request, "right": request["left"]}
        with self.assertRaisesRegex(AppError, "zero Gram gap"):
            check.prepare_request(zero_gap)
        with self.assertRaises(AppError):
            check.prepare_request({**request, "mask": [False, False, False]})

    def test_I06_D07_missing_planner_or_runtime_has_no_fallback(self):
        request = {"format": check.REQUEST, "operation": "matrix_product", "profile": "i64",
                   "left": [["1"]], "right": [["1"]]}
        with patch.object(check, "check_candidate", side_effect=AssertionError("silent fallback")):
            with self.assertRaises(AppError):
                check.execute(request, dispatch="installed", expectation=None)
            with self.assertRaises(AppError):
                check.execute(request, dispatch="provider_root", expectation=None, provider_root="/absent/provider")

    def test_narrowing_is_checked_separately_and_cancellation_does_not_prove_native_success(self):
        request = {"format": check.REQUEST, "operation": "matrix_product", "profile": "i128-to-i64",
                   "left": [[str(2**63)]], "right": [["1"]]}
        with self.assertRaises(AppError):
            check.check_candidate(request, {"matrix": [[str(2**63)]]})
        wide = check.check_candidate({**request, "profile": "i128"}, {"matrix": [[str(2**63)]]})
        self.assertFalse(wide["authority"]["native_execution_observed"])
        cancellation = {**request, "profile": "i64", "left": [[str(2**63-1), str(2**63-1)]],
                        "right": [["2"], ["-2"]]}
        exact = check.check_candidate(cancellation, {"matrix": [["0"]]})
        self.assertFalse(exact["authority"]["native_execution_observed"])
        self.assertFalse(exact["result"]["native_intermediate_overflow_observed"])

    def test_independent_matrix_profiles_and_schema_do_not_claim_native_execution(self):
        if run_in_locked_environment(self):
            return
        import jsonschema
        schema = json.loads(files("permansson_app").joinpath("data/schemas/external_arithmetic.v2.schema.json").read_text())
        jsonschema.Draft202012Validator.check_schema(schema)
        validator = jsonschema.Draft202012Validator(schema)
        for profile in sorted(check.PROFILES):
            request = {"format": check.REQUEST, "operation": "matrix_product", "profile": profile,
                       "left": [["1/2", "-1"], ["2", "3"]], "right": [["1", "2"], ["-3", "1/2"]]}
            receipt = check.check_candidate(request, {"matrix": [["7/2", "1/2"], ["-7", "11/2"]]})
            validator.validate(request)
            validator.validate(receipt)
            self.assertTrue(all(value is False for value in receipt["authority"].values()))
            changed = deepcopy(receipt)
            changed["authority"]["native_execution_observed"] = True
            with self.assertRaises(jsonschema.ValidationError):
                validator.validate(changed)
            with self.assertRaises(AppError):
                check.check_candidate(request, {"matrix": [["7/2", "-7"], ["1/2", "11/2"]]})


if __name__ == "__main__":
    unittest.main()
