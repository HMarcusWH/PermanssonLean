"""Independent exhaustive plan/path oracle for the neutral finite separators."""
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
from verification.research.composition.belief_feasibility import FiniteProblem, analyze


def fixture(*, reveal=False, mixed=False, reward=-1, horizon=2):
    return FiniteProblem(
        tuple(map(Q, (0, '1/2', '1/2') if mixed else (1, 0, 0))),
        tuple(tuple(tuple(map(Q, row)) for row in matrix) for matrix in (
            ((0, '1/2', '1/2'), (0, 1, 0), (0, 0, 1)),
            ((1, 0, 0), (0, 1, 0), (0, 0, 1)))),
        tuple(tuple(map(Q, row)) for row in (((1, 0, 0), (1, 0, 0), (0, 1, 0))
                                             if reveal else ((1, 0, 0),)*3)),
        ((0, 1), (0,), (1,)), (Q(reward),)*3, horizon)


def exhaustive(p):
    # Enumerate action maps on all potentially observable words. Zero-mass
    # branches never require an action. Enumerate physical paths, not Bellman scores.
    obs = tuple(j for j in range(len(p.likelihood[0])) if any(row[j] for row in p.likelihood))
    actions = range(len(p.rows))
    words = tuple(w for k in range(1, p.horizon+1) for w in product(obs, repeat=k))
    if len(words) > 10:
        raise ValueError('oracle plan bound')
    def score(choose):
        frontier = [(s, (), w) for s, w in enumerate(p.prior) if w]
        for t in range(p.horizon):
            future = []
            for s, word, mass in frontier:
                for j in obs:
                    weight = mass*p.likelihood[s][j]
                    if not weight:
                        continue
                    w = word+(j,)
                    c = choose(t, w)
                    if c not in p.menus[s]:
                        return None
                    for dest, prob in enumerate(p.rows[c][s]):
                        if prob:
                            future.append((dest, w, weight*prob))
            frontier = future
        if sum(mass for _, _, mass in frontier) != 1:
            raise AssertionError('path law mass')
        return sum((p.reward[s]*mass for s, _, mass in frontier), Q(0))
    values = []
    for plan in product(actions, repeat=len(words)):
        mapping = dict(zip(words, plan))
        v = score(lambda t, w: mapping[w])
        if v is not None:
            values.append(v)
    blind = [v for seq in product(actions, repeat=p.horizon)
             if (v := score(lambda t, w: seq[t])) is not None]
    return max(values) if values else None, max(blind) if blind else None


class HiddenSupportTests(unittest.TestCase):
    def test_dead_continuation_does_not_win_signed_objective(self):
        r = analyze(fixture())
        self.assertEqual(r['immediate'][0], (0, 1))
        self.assertEqual(r['viable'][0], (1,))
        self.assertEqual((r['optimum'], r['blind'], r['gain']), (Q(-1), Q(-1), Q(0)))

    def test_empty_common_menu_not_zero_reward(self):
        self.assertIsNone(analyze(fixture(mixed=True, reward=0))['optimum'])
        self.assertEqual(analyze(fixture(reward=0))['optimum'], Q(0))

    def test_observation_feasible_without_blind_sequence(self):
        r = analyze(fixture(reveal=True, mixed=True))
        self.assertEqual(r['optimum'], Q(-1))
        self.assertIsNone(r['blind'])
        self.assertIsNone(r['gain'])
        self.assertEqual(r['viable'], ((0,), (1,), ()))
        self.assertEqual(r['branch_masses'], (Q(1, 2), Q(1, 2), Q(0)))

    def test_impossible_branches_are_not_policies(self):
        r = analyze(fixture())
        self.assertEqual(r['branch_masses'], (Q(1), Q(0), Q(0)))
        self.assertEqual(r['immediate'][1:], ((), ()))
        self.assertEqual(r['viable'][1:], ((), ()))

    def test_horizon_zero(self):
        r = analyze(fixture(mixed=True, horizon=0))
        self.assertEqual((r['optimum'], r['blind']), (Q(-1), Q(-1)))

    def test_literal_plan_oracle(self):
        for reveal, mixed, reward, horizon in product((False, True), (False, True), (-1, 0, 1), (0, 1, 2)):
            p = fixture(reveal=reveal, mixed=mixed, reward=reward, horizon=horizon)
            r = analyze(p)
            self.assertEqual((r['optimum'], r['blind']), exhaustive(p), (reveal, mixed, reward, horizon))

    def test_malformed_subjects_rejected(self):
        p = fixture()
        for changes in ({'prior': (Q(0),)*3}, {'menus': ((True,), (0,), (1,))},
                        {'horizon': True}, {'reward': (Q(0),)*2}, {'menus': ((), (0,), (1,))}):
            with self.assertRaises(ValueError):
                replace(p, **changes)


if __name__ == '__main__':
    unittest.main()
