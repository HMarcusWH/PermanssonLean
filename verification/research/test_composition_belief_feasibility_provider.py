"""Hosted actual application-provider checks for the neutral R5c-01 separators."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
for p in (ROOT, APP):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from permansson_app.engines.belief_tree import propose_belief_tree
from permansson_app.receipts.belief_tree import check_belief_tree
from permansson_app.errors import AppError
from permansson_app.identity import rational_text
from test_composition_belief_feasibility import fixture, exhaustive
from verification.research.composition.belief_feasibility import analyze


def request(p):
    # Literal feasible rows only. Infeasible normalized extensions are not
    # inserted into the application source. Single strategic state: U is one.
    X = ["start", "left", "right"]
    A = ["a0", "a1"]
    O = ["o0", "o1", "o2"]
    rat = rational_text
    model = {
        "format": "Permansson.App.FiniteStrategicWorld.v1",
        "states": {"strategic": ["s"], "world": X, "actions": A},
        "feasible": [{"s": "s", "x": x, "actions": [A[c] for c in p.menus[i]]}
                     for i, x in enumerate(X)],
        "alpha": [{"s": "s", "x": x, "weights": {a: str(int(c == p.menus[i][0]))
                   for c, a in enumerate(A)}} for i, x in enumerate(X)],
        "P": [{"s": "s", "x": x, "a": A[c],
               "weights": {z: rat(v) for z, v in zip(X, p.rows[c][i])}}
              for i, x in enumerate(X) for c in p.menus[i]],
        "U": [{"s": "s", "x": x, "a": A[c], "xp": z, "weights": {"s": "1"}}
              for i, x in enumerate(X) for c in p.menus[i] for z in X]}
    return {"format": "Permansson.App.FiniteBeliefTreeRequest.v1", "model": model,
            "horizon": p.horizon, "observations": O,
            "prior": [{"s": "s", "x": x, "mass": rat(v)} for x, v in zip(X, p.prior)],
            "likelihoods": [{"x": x, "weights": {o: rat(v) for o, v in zip(O, row)}}
                            for x, row in zip(X, p.likelihood)],
            "terminal_rewards": [{"s": "s", "x": x, "value": rat(v)}
                                 for x, v in zip(X, p.reward)]}


class HiddenSupportProviderTests(unittest.TestCase):
    def test_exact_provider_and_oracle(self):
        for reveal, mixed, reward, horizon in product((False, True), (False, True), (-1, 0, 1), (1, 2)):
            with self.subTest(reveal=reveal, mixed=mixed, reward=reward, horizon=horizon):
                p = fixture(reveal=reveal, mixed=mixed, reward=reward, horizon=horizon)
                raw = request(p)
                r = analyze(p)
                self.assertEqual((r["optimum"], r["blind"]), exhaustive(p))
                if r["optimum"] is None:
                    with self.assertRaises(AppError) as err:
                        propose_belief_tree(raw)
                    self.assertEqual(err.exception.code, "BELIEF_TREE_COMMON_MENU")
                    continue
                receipt = propose_belief_tree(raw)
                checked = check_belief_tree(raw, receipt)
                self.assertEqual(checked["status"], "PASS")
                self.assertTrue(checked["terminal_law_from_actual_P_U"])
                self.assertEqual(Q(receipt["optimal_expected_terminal_reward"]), r["optimum"])
                blind = receipt["best_blind_action_sequence_reward"]
                gain = receipt["value_of_observation_history"]
                self.assertEqual(Q(blind) if blind is not None else None, r["blind"])
                self.assertEqual(Q(gain) if gain is not None else None, r["gain"])
                self.assertEqual(receipt["lean_status"], "NOT_EXECUTED")
                self.assertFalse(receipt["scientific_claims_verified"])

    def test_legal_now_not_necessarily_viable(self):
        raw = request(fixture())
        receipt = propose_belief_tree(raw)
        self.assertEqual(check_belief_tree(raw, receipt)["status"], "PASS")
        rows = receipt["optimal_policy_tree"]["observations"]
        self.assertEqual(rows[0]["available_actions"], ["a0", "a1"])
        self.assertEqual(rows[0]["action_scores"], {"a1": "-1"})
        for row in rows[1:]:
            self.assertTrue(row["unreachable"])
            self.assertIsNone(row["posterior"])
            self.assertIsNone(row["selected_action"])

    def test_missing_blind_is_undefined(self):
        raw = request(fixture(reveal=True, mixed=True))
        receipt = propose_belief_tree(raw)
        self.assertEqual(check_belief_tree(raw, receipt)["status"], "PASS")
        self.assertEqual(receipt["optimal_expected_terminal_reward"], "-1")
        self.assertIsNone(receipt["best_blind_action_sequence_reward"])
        self.assertIsNone(receipt["value_of_observation_history"])


if __name__ == "__main__":
    unittest.main()
