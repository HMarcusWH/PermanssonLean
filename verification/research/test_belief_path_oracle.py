"""Literal enumeration regressions independent of the application solver."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from verification.research.composition.belief_path_oracle import analyze, histories, path_law

PRIOR = (F(1, 2), F(1, 2))
Q = ((F(3, 4), F(1, 4), F(0)), (F(1, 4), F(3, 4), F(0)))
K = (((F(1), F(0)), (F(0), F(1))), ((F(1, 2), F(1, 2)), (F(1), F(0))))
R = (F(1), F(0))


class LiteralBeliefPathTests(unittest.TestCase):
    def test_complete_plan_enumeration(self):
        _, words = histories(Q)
        laws = [path_law(PRIOR, Q, K, lambda h: p.get(h, 0))
                for a in product(range(2), repeat=len(words))
                for p in (dict(zip(words, a)),)]
        self.assertEqual(len(laws), 64)
        self.assertEqual(max(law[0] for law in laws), F(55, 64))
        plan = max((dict(zip(words, a)) for a in product(range(2), repeat=len(words))),
                   key=lambda p: path_law(PRIOR, Q, K, lambda h: p.get(h, 0))[0])
        result = analyze(PRIOR, Q, K, R, plan)
        self.assertEqual(result["law"], (F(55, 64), F(9, 64)))
        self.assertEqual(result["blind"], F(3, 4))
        self.assertEqual(result["gain"], F(7, 64))
        self.assertEqual(result["initial_observation_law"], (F(1, 2), F(1, 2), F(0)))

    def test_delayed_first_observation_is_not_equivalent(self):
        # Remove the initial readout from the entire policy history, not just
        # the first decision. A constant first action alone need not lose value.
        best = max(path_law(PRIOR, Q, K,
                            lambda h: a if len(h) == 1 else b[h[-1]] if h[-1] < 2 else 0)[0]
                   for a in range(2) for b in product(range(2), repeat=2))
        self.assertEqual(best, F(27, 32))
        self.assertLess(best, F(55, 64))

    def test_malformed_and_incomplete_inputs(self):
        _, words = histories(Q)
        plan = dict.fromkeys(words, 0)
        for bad in ((F(1), F(1)), (0.5, 0.5), (True, F(0))):
            with self.assertRaises(ValueError):
                analyze(bad, Q, K, R, plan)
        with self.assertRaises(ValueError):
            analyze(PRIOR, Q, K, R, {})
        with self.assertRaises(ValueError):
            analyze(PRIOR, Q, K, (F(0), F(1)), plan)
        with self.assertRaises(ValueError):
            analyze(PRIOR, Q, K, R, dict.fromkeys(words, True))


if __name__ == "__main__":
    unittest.main()
