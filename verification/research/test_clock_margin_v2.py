"""Full-domain actual clock enclosures, cancellation and threshold controls."""
import copy
from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.composition_v2.clock_margin import REQUEST, absolute_interval, compute, verify
from permansson_app.proof.clock_margin_v2 import emit_source


def fixture(kind="endpoint", order=4):
    p = ROOT / "apps/permansson/application-successor/src/permansson_app/data/generalized_r6.v1.json"
    old = json.loads(p.read_text())["subject"]
    raw = {key: old[key] for key in ("reference", "intervention", "approximate", "approximate_intervention", "comparison")}
    prop = {"kind": kind, "region": [True, True, False]} if kind == "killed" else {"kind": kind, "score": ["1", "1", "0"]}
    if kind == "signed_endpoint":
        prop.update(score=["1", "-1", "0"], score_bound="1")
    raw.update(format=REQUEST, target="alpha", property=prop,
               initial_laws=[{"name": "mixed", "weights": ["1/2", "1/2", "0"]}],
               clock_rate="1", time="1", order=order, threshold="1/4")
    return raw


class ClockMarginTests(unittest.TestCase):
    def test_complete_domain_and_actual_separate_legs(self):
        raw = fixture()
        out = compute(raw)
        self.assertTrue(verify(raw, out))
        for invalid in (None, [], "", 0, False, {}):
            with self.subTest(receipt=invalid):
                self.assertFalse(verify(raw, invalid))
        self.assertEqual(out["comparison_count"], 3)
        self.assertEqual(len(out["points"]), 4)
        self.assertTrue(all(len(item["points"]) == 3 for item in out["points"]))
        self.assertTrue(all(Fraction(v) > 0 for v in out["actual_observable_error_upper"].values()))
        self.assertEqual(out["verification"]["error_source"], "ACTUAL_MODEL_OBSERVABLE_ENCLOSURES")
        self.assertEqual(out["verification"]["analytic_tv_expression_authority"], "NOT_USED")
        self.assertEqual(out["strict_threshold_decision"], "PROVED_GREATER")
        self.assertLessEqual(Fraction(out["transport_lower"]), Fraction(out["approximate_margin_interval"][0]))

    def test_signed_cancellation_before_absolute_and_minimum(self):
        out = compute(fixture("signed_endpoint"))
        self.assertTrue(all(Fraction(row["reference_absolute_effect"][0]) > 0 for row in out["domain"][:2]))
        self.assertEqual(out["domain"][2]["reference_absolute_effect"][0], "0")
        self.assertEqual(out["reference_margin_interval"][0], "0")
        self.assertEqual(out["approximate_margin_interval"][0], "0")
        self.assertEqual(out["minimum_upper_witness"], 2)

    def test_absolute_interval_outward_all_signs(self):
        self.assertEqual(absolute_interval(Fraction(-5), Fraction(-2)), (2, 5))
        self.assertEqual(absolute_interval(Fraction(-5), Fraction(2)), (0, 5))
        self.assertEqual(absolute_interval(Fraction(2), Fraction(5)), (2, 5))
        self.assertEqual(absolute_interval(Fraction(0), Fraction(0)), (0, 0))
        with self.assertRaises(ValueError):
            absolute_interval(2, 1)

    def test_crossing_threshold_is_unresolved(self):
        raw = fixture(order=0)
        raw["threshold"] = "1/2"
        out = compute(raw)
        self.assertEqual(out["strict_threshold_decision"], "UNRESOLVED")
        self.assertEqual(out["approximate_margin_interval"][0], "0")

    def test_zero_time_and_self_loops_are_literal(self):
        for kind in ("endpoint", "signed_endpoint", "killed"):
            raw = fixture(kind, 0)
            raw["time"] = "0"
            out = compute(raw)
            self.assertEqual(out["approximate_margin_interval"], ["0", "0"])
            self.assertEqual(out["actual_observable_error_upper"], {"baseline": "0", "intervention": "0"})
            self.assertEqual(out["transport_lower"], "0")
            self.assertEqual(out["strict_threshold_decision"], "PROVED_AT_MOST")
            if kind == "killed":
                for role in out["points"]:
                    outside = next(point for point in role["points"] if point["state"] == ["s", "exit"])
                    self.assertEqual(outside["evidence"]["interval"], ["0", "0"])

    def test_killed_path_differs_from_endpoint_when_reentry_possible(self):
        end = fixture()
        for key in ("reference", "intervention", "approximate", "approximate_intervention"):
            for row in end[key]["P"]:
                if row["x"] == "exit":
                    row["weights"] = {"safe": "1", "other": "0", "exit": "0"}
        killed = copy.deepcopy(end)
        killed["property"] = {"kind": "killed", "region": [True, True, False]}
        e, k = compute(end), compute(killed)
        self.assertNotEqual(e["points"][1]["points"][0]["evidence"]["interval"],
                            k["points"][1]["points"][0]["evidence"]["interval"])
        self.assertFalse(verify(killed, e))

    def test_missing_start_or_model_leg_and_forged_authority_fail(self):
        raw = fixture()
        out = compute(raw)
        for key in ("points", "domain"):
            bad = copy.deepcopy(out)
            bad[key].pop()
            self.assertFalse(verify(raw, bad))
        for key in ("transport_lower", "minimum_upper_witness", "approximate_margin_interval", "generators"):
            bad = copy.deepcopy(out)
            bad[key] = None
            self.assertFalse(verify(raw, bad))
        bad = copy.deepcopy(out)
        bad["verification"]["native_lean"] = "PASSED"
        self.assertFalse(verify(raw, bad))

    def test_source_binds_typed_laws_complete_domain_and_mixtures(self):
        for kind in ("endpoint", "signed_endpoint", "killed"):
            raw = fixture(kind, 2)
            out = compute(raw)
            source, meta = emit_source(raw, out)
            self.assertIn("actual_complete_domain_margin", source)
            self.assertIn("generatorB_valid", source)
            self.assertIn("reference_role_checked", source)
            self.assertIn("mixB0_identity", source)
            self.assertIn("domain_boundsD", source)
            self.assertIn("actual_killed_enclosure" if kind == "killed" else "actual_endpoint_enclosure", source)
            if kind == "killed":
                self.assertNotIn("Matrix.one_mulVec g", source)
            else:
                lines = source.splitlines()
                score = next(line for line in lines if line.startswith("noncomputable def g "))
                for alias in "BJCD":
                    with self.subTest(kind=kind, role=alias):
                        value = f"v{alias}0"
                        self.assertIn(score.replace("def g ", f"def {value} "), lines)
                        self.assertIn(f"private theorem values{alias}0 : ((typedMatrix w{alias})^0).mulVec g = {value} := by\n"
                                      "  rw [pow_zero]; exact Matrix.one_mulVec g\n", source)
            self.assertNotIn("sorry", source)
            self.assertNotIn("native_decide", source)
            self.assertEqual(meta["native_lean"], "NOT_EXECUTED")
            Path(f"/tmp/PermanssonClockR7V2_{kind}.lean").write_text(source)

    def test_bad_clock_invalid_ratio_and_unbounded_score_rejected(self):
        changes = [("clock_rate", "0"), ("time", "-1"), ("time", "6")]
        for key, value in changes:
            raw = fixture(order=4)
            raw[key] = value
            with self.assertRaises(ValueError):
                compute(raw)
        raw = fixture("signed_endpoint")
        raw["property"]["score"][0] = "2"
        with self.assertRaisesRegex(ValueError, "declared absolute bound"):
            compute(raw)

    def test_changed_roles_clock_or_property_cannot_replay(self):
        raw = fixture()
        out = compute(raw)
        for key, value in (("time", "0"), ("clock_rate", "2"), ("threshold", "0")):
            self.assertFalse(verify(dict(raw, **{key: value}), out))
        bad = copy.deepcopy(raw)
        bad["intervention"]["P"][0]["weights"] = {"safe": "0", "other": "1", "exit": "0"}
        with self.assertRaisesRegex(Exception, "P changed"):
            compute(bad)

    def test_initial_law_must_be_complete_and_normalized(self):
        for weights in (["1/2", "1/2"], ["1/2", "1/4", "0"], ["-1/2", "3/2", "0"]):
            raw = fixture()
            raw["initial_laws"][0]["weights"] = weights
            with self.assertRaises(ValueError):
                compute(raw)
        raw = fixture()
        raw["initial_laws"].append(raw["initial_laws"][0])
        with self.assertRaises(ValueError):
            compute(raw)

    def test_independent_interval_receiver_is_not_optional(self):
        with patch("permansson_app.composition_v2.clock_margin.check_interval", return_value=False):
            with self.assertRaisesRegex(ValueError, "independent exact clock interval"):
                compute(fixture())

    def test_user_supplied_conditional_error_cannot_be_promoted(self):
        raw = fixture()
        raw["baseline_error"] = "0"
        with self.assertRaises(ValueError):
            compute(raw)


if __name__ == "__main__":
    unittest.main()
