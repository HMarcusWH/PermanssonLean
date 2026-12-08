"""Receiving controls. The separate native qualification command requires pinned source and binaries."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "apps/permansson/application-successor/src")]

from permansson_app.engines.lp_types import parse_lp  # noqa: E402
from research.post_v201.compatibility.encabulator_qualification import interval  # noqa: E402
from research.post_v201.compatibility.external_lp import reflect, standard_form  # noqa: E402


class ExternalLPTests(unittest.TestCase):
    def test_original_max_min_offset(self):
        max_lp, min_lp = interval(), interval("minimize")
        for model, primal, dual, objective in (
            (max_lp, ["3", "0"], "-1", "2"),
            (min_lp, ["0", "3"], "0", "-1"),
        ):
            mapped = standard_form(model)
            report = reflect(model, mapped, {"kind": "optimal", "primal": primal, "dual": [dual]})
            self.assertEqual(report["receipt"]["objective_value"], objective)
            self.assertEqual(report["receipt"]["primal"], [objective])
            self.assertEqual(report["status"], "OPTIMAL_VERIFIED")
            self.assertEqual(report["receiver_check"]["proof_status"], "NOT_EXECUTED")

    def test_slack_and_signed_dual(self):
        model = interval()
        mapped = standard_form(model)
        witness = {"kind": "optimal", "primal": ["3", "0"], "dual": ["-1"]}
        self.assertEqual(mapped["columns"], ["variable:x", "slack:bound:x"])
        with self.assertRaisesRegex(ValueError, "slack"):
            reflect(model, mapped, {**witness, "primal": ["3", "1"]})
        with self.assertRaisesRegex(ValueError, "dual"):
            reflect(model, mapped, {**witness, "dual": ["1"]})

    def test_tied_fractional_optimum_and_equality_row_order(self):
        coeff = {"x": "1", "y": "1"}
        row = {"id": "sum", "relation": "=", "coefficients": coeff, "rhs": "1/2"}
        model = {
            "format": "Permansson.App.ExactLP.v1",
            "variables": ["x", "y"],
            "objective": {"sense": "maximize", "coefficients": coeff},
            "bounds": {name: {"lower": "0", "upper": None} for name in coeff},
            "constraints": [row, {**row, "id": "duplicate", "relation": "<="}],
        }
        mapped = standard_form(model)
        self.assertEqual(mapped["rows"], ["sum:le", "sum:ge", "duplicate:le"])
        for point in [["1/2", "0"], ["1/4", "1/4"], ["0", "1/2"]]:
            w = {"kind": "optimal", "primal": point + ["0"] * 3, "dual": ["-1", "0", "0"]}
            checked = reflect(model, mapped, w)
            self.assertEqual(checked["receipt"]["primal"], point)
            self.assertEqual(checked["receipt"]["objective_value"], "1/2")
        for field in ("rows", "columns"):
            changed = deepcopy(mapped)
            changed[field].reverse()
            with self.assertRaisesRegex(ValueError, "identities"):
                reflect(model, changed, w)

    def test_strict_farkas(self):
        model = interval(
            lower="0",
            upper=None,
            rows=[{"id": "negative", "relation": "<=", "coefficients": {"x": "1"}, "rhs": "-1"}],
        )
        mapped = standard_form(model)
        w = {"kind": "infeasible", "dual": ["1"]}
        self.assertEqual(reflect(model, mapped, w)["status"], "INFEASIBILITY_VERIFIED")
        for bad in ("0", "-1"):
            with self.assertRaisesRegex(ValueError, "Farkas"):
                reflect(model, mapped, {**w, "dual": [bad]})

    def test_foreign_equal_objective_dropped_row_and_changed_rhs(self):
        model = interval()
        altered = interval(lower="0")
        w = {"kind": "optimal", "primal": ["2", "0"], "dual": ["-1"]}
        self.assertEqual(reflect(altered, standard_form(altered), w)["receipt"]["objective_value"], "2")
        with self.assertRaisesRegex(ValueError, "identities"):
            reflect(model, standard_form(altered), w)
        for field in ("constraints", "rhs"):
            forged = standard_form(model)
            forged["problem"][field].clear()
            with self.assertRaisesRegex(ValueError, "identities"):
                reflect(model, forged, w)

    def test_normalized_dimension_cap_and_empty_system(self):
        names = [f"x{i}" for i in range(6)]
        coefficients = dict.fromkeys(names, "0")
        model = {
            "format": "Permansson.App.ExactLP.v1",
            "variables": names,
            "objective": {"sense": "maximize", "coefficients": coefficients},
            "bounds": {x: {"lower": "0", "upper": None} for x in names},
            "constraints": [
                {"id": f"r{i}", "coefficients": coefficients, "relation": "=", "rhs": "0"}
                for i in range(10)
            ],
        }
        self.assertEqual(len(parse_lp(model).A), 20)
        with self.assertRaisesRegex(ValueError, "dimensions"):
            standard_form(model)
        model["constraints"].pop()
        self.assertEqual(len(standard_form(model)["columns"]), 24)
        with self.assertRaisesRegex(ValueError, "dimensions"):
            standard_form(interval(upper=None))

    def test_unbounded_result_keeps_its_native_type(self):
        model = interval(
            lower="0",
            upper=None,
            rows=[{"id": "lower", "relation": ">=", "coefficients": {"x": "1"}, "rhs": "0"}],
        )
        mapped = standard_form(model)
        w = {"kind": "unbounded", "primal": ["0", "0"], "ray": ["1", "1"]}
        result = reflect(model, mapped, w)
        self.assertEqual(result["goal"]["type"], "linearProgramUnbounded")
        self.assertNotIn("receipt", result)
        self.assertIsNone(result["receiver_check"])
        for ray in (["0", "0"], ["1", "0"], ["-1", "-1"]):
            with self.assertRaisesRegex(ValueError, "ray"):
                reflect(model, mapped, {**w, "ray": ray})

    def test_canonical_rational_and_witness_shape(self):
        model = interval()
        mapped = standard_form(model)
        w = {"kind": "optimal", "primal": ["3", "0"], "dual": ["-1"]}
        for value in (3, "03", "6/2", "-0", True):
            with self.assertRaises(ValueError):
                reflect(model, mapped, {**w, "primal": [value, "0"]})
        for value in (None, {}, {"kind": []}, {**w, "status": "verified"}, {**w, "dual": []}):
            with self.assertRaises(ValueError):
                reflect(model, mapped, value)


if __name__ == "__main__":
    unittest.main()
