"""Both terms in the R6 bridge, frozen source roles and independent forward replay."""
import copy
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"apps/permansson/application-successor/src"))
from permansson_app.engines.equilibrium_transport import produce
from permansson_app.errors import AppError
from permansson_app.receipts.equilibrium_transport import verify


def fixture():
    path = ROOT/"apps/permansson/application-successor/src/permansson_app/data/generalized_r6.v1.json"
    return json.loads(path.read_text())["subject"]


class EquilibriumTransportTests(unittest.TestCase):
    def test_both_nonzero_budgets(self):
        raw = fixture()
        out = produce(raw)
        self.assertTrue(verify(raw,out))
        self.assertEqual([x["prefix"] for x in out["legs"]],["271/1000"]*2)
        self.assertEqual(out["lower"],"229/500")
        self.assertEqual([x["approximate"] for x in out["effects"]],["91/125"]*2)
        for key in ("lower","positive_transport","effects","legs"):
            forged = copy.deepcopy(out)
            forged[key] = None
            self.assertFalse(verify(raw,forged))

    def test_all_tied_versus_unverified_gap(self):
        raw = fixture()
        raw["game"]["row_payoff"] = [["7"],["7"]]
        self.assertEqual(produce(raw)["regret_original_units"],["0","0"])
        raw["game"]["gap"] = "1"
        with self.assertRaises(ValueError):
            produce(raw)

    def test_equal_marginals_with_different_correlated_joint_law(self):
        raw = fixture()
        g = raw["game"]
        g.update(row_actions=["A","B"],column_actions=["C","D"],row_policy=["1/2"]*2,
                 column_policy=["1/2"]*2,row_payoff=[["0","0"]]*2,column_payoff=[["0","0"]]*2)
        for key in ("reference","intervention","approximate","approximate_intervention"):
            w = raw[key]
            names = ["A_C","A_D","B_C","B_D"]
            w["states"]["actions"] = names
            for row in w["feasible"]:
                row["actions"] = names
            for row in w["alpha"]:
                row["weights"] = dict(zip(names,["1/2","0","0","1/2"]))
            for primitive in ("P","U"):
                w[primitive] = [dict(row,a=a) for row in w[primitive] if row["a"]=="Stay_Hold" for a in names]
        with self.assertRaisesRegex(ValueError,"joint law"):
            produce(raw)

    def test_dropped_comparison_start(self):
        raw = fixture()
        out = produce(raw)
        out["effects"].pop()
        self.assertFalse(verify(raw,out))

    def test_swapped_actor_order(self):
        raw = fixture()
        raw["game"]["row_actions"].reverse()
        with self.assertRaisesRegex(ValueError,"action names"):
            produce(raw)

    def test_wrong_property_horizon(self):
        raw = fixture()
        out = produce(raw)
        for k,v in [("horizon",0),("property_set",[["s","exit"]])]:
            self.assertFalse(verify(dict(raw,**{k:v}),out))

    def test_changed_p_disguised_as_strategic_intervention(self):
        raw = fixture()
        w = raw["intervention"]
        w["P"][0]["weights"] = dict(safe="0",other="1",exit="0")
        with self.assertRaisesRegex(AppError,"P changed"):
            produce(raw)

    def test_regret_without_verified_reference_distance(self):
        raw = fixture()
        del raw["approximate"]
        with self.assertRaises(ValueError):
            produce(raw)

    def test_changed_physical_world_between_protocols_is_measured(self):
        raw = fixture()
        for key in ("approximate","approximate_intervention"):
            raw[key]["P"][0]["weights"] = dict(safe="3/4",other="0",exit="1/4")
        out = produce(raw)
        self.assertTrue(verify(raw,out))
        self.assertEqual(out["legs"][0]["joint"],"13/40")
