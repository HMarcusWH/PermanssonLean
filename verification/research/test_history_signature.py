"""Finite common-stage interventions, full word laws, and exact TV."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] /
                       "apps/permansson/application-successor/src"))
from permansson_app.engines.history_quotient import produce
from permansson_app.history_contract import PROFILE
from permansson_app.receipts.history_quotient import check


def protocol(states=("a", "b"), marks=("0", "1")):
    states, marks = list(states), list(marks)
    labels = ["baseline", "treat"]
    return {
        "profile": PROFILE, "states": states, "marks": marks, "labels": labels,
        "baseline": labels[0], "initial": {x: f"1/{len(states)}" for x in states},
        "readouts": dict.fromkeys(states, "r"), "stage": 0, "horizon": 1,
        "pair": states[:2], "comparison": states[:],
        "rows": {j: {s: [[marks[0], s, "1"]] for s in states} for j in labels},
    }


class Signatures(unittest.TestCase):
    def test_same_readout_and_baseline_future_but_different_intervention_future(self):
        s = protocol()
        s["rows"]["treat"]["b"] = [["1","b","1"]]
        r = produce(s)
        self.assertEqual(r["laws"]["baseline"][0], r["laws"]["baseline"][1])
        self.assertEqual(r["max_tv"], "1")
        self.assertFalse(r["equal_signature"])
        self.assertTrue(check(s,r))

    def test_same_marginals_different_marked_law(self):
        s = protocol(("a","b","z0","z1"))
        s["horizon"] = 2
        for rows in s["rows"].values():
            rows["a"] = [["0","z0","1/2"],["1","z1","1/2"]]
            rows["b"] = [["0","z1","1/2"],["1","z0","1/2"]]
            rows["z1"] = [["1","z1","1"]]
        r = produce(s)
        self.assertEqual(r["laws"]["baseline"], [["1/2","0","0","1/2"],["0","1/2","1/2","0"]])
        self.assertEqual(r["max_tv"], "1")
        self.assertTrue(check(s,r))

    def test_missing_label(self):
        s = protocol()
        del s["rows"]["treat"]
        with self.assertRaises(ValueError):
            produce(s)
        self.assertFalse(check(s,{}))

    def test_null_undefined_conditional_history(self):
        s = protocol()
        s["initial"] = {"a":"1","b":"0"}
        with self.assertRaisesRegex(ValueError, "zero baseline"):
            produce(s)
        self.assertFalse(check(s,{}))

    def test_support_uses_baseline_history_before_treatment(self):
        s = protocol()
        s["stage"] = 1
        s["rows"]["baseline"]["b"] = [["0","a","1"]]
        with self.assertRaisesRegex(ValueError, "zero baseline"):
            produce(s)
        s["rows"]["baseline"]["b"] = [["0","a","1/2"],["0","b","1/2"]]
        r = produce(s)
        self.assertEqual(r["pair_support"], ["3/4","1/4"])
        self.assertTrue(check(s,r))

    def test_invalid_probability_and_complete_alphabet_budget(self):
        for mass in ["1/0", "0.5", "2/2", "-1", "2"]:
            s = protocol()
            s["rows"]["baseline"]["b"][0][-1] = mass
            with self.assertRaises(ValueError):
                produce(s)
            self.assertFalse(check(s,{}))
        s = protocol()
        s["horizon"] = 16
        with self.assertRaisesRegex(ValueError, "budget exceeded"):
            produce(s)

    def test_different_remaining_horizons(self):
        s = protocol()
        r = produce(s)
        for key in ["stage","horizon"]:
            other = deepcopy(s)
            other[key] += 1
            self.assertFalse(check(other,r))

    def test_distinct_readouts_with_zero_future_law_distance(self):
        s = protocol()
        s["readouts"]["b"] = "other"
        r = produce(s)
        self.assertEqual(r["max_tv"], "0")
        self.assertFalse(r["equal_signature"])
        self.assertTrue(check(s,r))

    def test_empty_future_and_same_restart(self):
        s = protocol()
        s["horizon"], s["pair"] = 0, ["a","a"]
        r = produce(s)
        self.assertEqual(r["words"], [[]])
        self.assertTrue(r["equal_signature"])
        self.assertTrue(check(s,r))
