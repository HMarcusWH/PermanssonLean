"""Whole-domain marked R6 receiving controls; Lean execution is a separate gate."""
import copy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.composition_v2.equilibrium_path import REQUEST, compute, verify
from permansson_app.proof.equilibrium_path_v2 import emit_source


def fixture(horizon=3):
    p = ROOT / "apps/permansson/application-successor/src/permansson_app/data/generalized_r6.v1.json"
    raw = json.loads(p.read_text())["subject"]
    raw["format"] = REQUEST
    del raw["property_set"]
    raw["horizon"] = horizon
    marks = ["Inside", "Outside"]
    raw["property"] = {"marks": marks, "state_marks": [
        {"state": ["s", x], "mark": "Outside" if x == "exit" else "Inside"}
        for x in ("safe", "other", "exit")],
        "word_scores": [{"word": list(word), "score": "1" if "Outside" not in word else "0"}
                        for word in product(marks, repeat=horizon + 1)]}
    return raw


class MarkedR6Tests(unittest.TestCase):
    def test_exact_survival_specialization_both_legs_and_complete_starts(self):
        raw = fixture()
        out = compute(raw)
        self.assertTrue(verify(raw, out))
        for invalid in (None, [], "", 0, False, {}):
            with self.subTest(receipt=invalid):
                self.assertFalse(verify(raw, invalid))
        self.assertEqual(out["reference_margin"], "1")
        self.assertEqual(out["lower"], "229/500")
        self.assertEqual([x["prefix"] for x in out["legs"]], ["271/1000"] * 2)
        self.assertEqual([x["approximate"] for x in out["effects"]], ["91/125"] * 2)
        self.assertEqual(out["verification"]["native_lean"], "NOT_EXECUTED")

    def test_non_survival_order_sensitive_bounded_score(self):
        raw = fixture(2)
        for row in raw["property"]["word_scores"]:
            row["score"] = "1/3" if row["word"] == ["Inside", "Inside", "Outside"] else "0"
        out = compute(raw)
        self.assertTrue(verify(raw, out))
        self.assertEqual(out["effects"][0]["approximate_baseline"], "3/100")
        self.assertEqual(out["effects"][0]["reference_baseline"], "0")
        self.assertEqual(out["effects"][0]["reference_intervention"], "0")
        self.assertEqual(out["scope"], "COMPLETE_FINITE_JOINT_STATE_MARKED_PREFIX_SCORE")

    def test_zero_horizon_has_no_fictitious_transition(self):
        out = compute(fixture(0))
        self.assertEqual(out["lower"], "0")
        self.assertTrue(all(x["prefix"] == "0" for x in out["legs"]))
        self.assertTrue(all(x["reference"] == "0" for x in out["effects"]))

    def test_dropped_start_and_role_swaps_fail_receipt(self):
        raw = fixture()
        out = compute(raw)
        for key in ("effects", "legs"):
            bad = copy.deepcopy(out)
            bad[key].pop()
            self.assertFalse(verify(raw, bad))
        bad = copy.deepcopy(raw)
        bad["reference"], bad["approximate"] = bad["approximate"], bad["reference"]
        with self.assertRaises(ValueError):
            compute(bad)

    def two_player(self, raw, row_policy, column_policy):
        g = raw["game"]
        g.update(row_actions=["A", "B"], column_actions=["C", "D"],
                 row_policy=row_policy, column_policy=column_policy,
                 row_payoff=[["1", "-1"], ["-1", "1"]],
                 column_payoff=[["-1", "1"], ["1", "-1"]], epsilon="0")
        names = ["A_C", "A_D", "B_C", "B_D"]
        from permansson_app.identity import rational_text
        weights = [rational_text(Fraction(p) * Fraction(q)) for p in row_policy for q in column_policy]
        for role in ("reference", "intervention", "approximate", "approximate_intervention"):
            world = raw[role]
            world["states"]["actions"] = names
            for row in world["feasible"]: row["actions"] = names
            for row in world["alpha"]: row["weights"] = dict(zip(names, weights))
            for primitive in ("P", "U"):
                world[primitive] = [dict(row, a=a) for row in world[primitive]
                                      if row["a"] == "Stay_Hold" for a in names]
        return raw

    def test_i12_d05_equal_marginals_do_not_replace_the_reference_joint_policy(self):
        raw = self.two_player(fixture(1), ["1/2", "1/2"], ["1/2", "1/2"])
        compute(raw)
        for row in raw["reference"]["alpha"]:
            row["weights"] = dict(zip(raw["reference"]["states"]["actions"], ["1/2", "0", "0", "1/2"]))
        with self.assertRaisesRegex(ValueError, "joint law"):
            compute(raw)

    def test_i12_d06_separate_best_response_projections_do_not_imply_nash(self):
        # In matching pennies, best responses against p=q=(3/4,1/4)
        # are row A and column D. Together (A,D) is not an equilibrium.
        raw = self.two_player(fixture(1), ["1", "0"], ["0", "1"])
        with self.assertRaisesRegex(ValueError, "original payoff units"):
            compute(raw)
        raw["game"]["epsilon"] = "2"
        out = compute(raw)
        self.assertEqual(out["regret_original_units"], ["2", "0"])
        self.assertFalse(out["verification"]["regret_implies_policy_distance"])

    def test_complete_table_and_state_map_are_required(self):
        for key in ("state_marks", "word_scores"):
            raw = fixture()
            raw["property"][key].pop()
            with self.assertRaises(ValueError):
                compute(raw)
        raw = fixture()
        raw["property"]["word_scores"][-1] = raw["property"]["word_scores"][0]
        with self.assertRaises(ValueError):
            compute(raw)

    def test_action_marks_and_unbounded_scores_rejected(self):
        raw = fixture()
        raw["property"]["action_marks"] = ["Stay", "Exit"]
        with self.assertRaises(ValueError):
            compute(raw)
        for score in ("-1/3", "4/3"):
            raw = fixture()
            raw["property"]["word_scores"][0]["score"] = score
            with self.assertRaises(Exception):
                compute(raw)

    def test_all_tied_needs_no_positive_gap_and_unknown_gap_rejected(self):
        raw = fixture()
        raw["game"]["row_payoff"] = [["7"], ["7"]]
        self.assertEqual(compute(raw)["regret_original_units"], ["0", "0"])
        raw["game"]["gap"] = "1"
        with self.assertRaises(ValueError):
            compute(raw)

    def test_regret_checked_in_original_units(self):
        raw = fixture()
        raw["game"]["row_payoff"] = [["-7"], ["13"]]
        raw["game"]["epsilon"] = "19"
        with self.assertRaisesRegex(ValueError, "original payoff units"):
            compute(raw)
        raw["game"]["epsilon"] = "20"
        self.assertEqual(compute(raw)["regret_original_units"], ["20", "0"])

    def test_changed_intervention_physical_role_rejected(self):
        raw = fixture()
        raw["intervention"]["P"][0]["weights"] = {"safe": "0", "other": "1", "exit": "0"}
        with self.assertRaisesRegex(Exception, "P changed"):
            compute(raw)

    def test_independent_primitive_replay_detects_corrupt_induced_engine(self):
        raw = fixture()
        with patch("permansson_app.composition_v2.equilibrium_path.induced_kernel",
                   return_value=[[Fraction(int(i == j)) for j in range(3)] for i in range(3)]):
            with self.assertRaisesRegex(ValueError, "independent marked-word"):
                compute(raw)

    def test_bound_and_authority_forgery_rejected(self):
        raw = fixture()
        out = compute(raw)
        for field in ("lower", "reference_margin", "scope", "mark_scope", "subject"):
            bad = copy.deepcopy(out)
            bad[field] = "FORGED"
            self.assertFalse(verify(raw, bad))
        bad = copy.deepcopy(out)
        bad["verification"]["native_lean"] = "PASSED"
        self.assertFalse(verify(raw, bad))

    def test_literal_source_receives_actual_prefix_theorem(self):
        raw = fixture(2)
        out = compute(raw)
        source, meta = emit_source(raw, out)
        self.assertIn("Composition.FiniteMarkedPathPortV2", source)
        self.assertIn("scoreTable", source)
        self.assertIn("actual_marked_margin_transport", source)
        self.assertIn("Premises subject", source)
        self.assertNotIn("sorry", source)
        self.assertNotIn("native_decide", source)
        self.assertEqual(meta["native_lean"], "NOT_EXECUTED")
        Path("/tmp/PermanssonMarkedR6V2_Fixture.lean").write_text(source)

    def test_complete_work_budget_precedes_enumeration(self):
        raw = fixture()
        raw["horizon"] = 16
        with self.assertRaisesRegex(ValueError, "complete path or word"):
            compute(raw)

    def test_property_and_horizon_cannot_be_substituted(self):
        raw = fixture()
        out = compute(raw)
        raw["property"]["word_scores"][0]["score"] = "1/2"
        self.assertFalse(verify(raw, out))
        self.assertFalse(verify(fixture(2), out))


if __name__ == "__main__":
    unittest.main()
