"""Exact discriminators for countable measurable epsilon-optimal control.

No finite search is promoted to the Lean theorem over the entire countable menu.
The formulas here have separately visible full-menu algebraic bounds.
"""
from fractions import Fraction as Q
import unittest


def score(action):
    return Q(action, action + 1)


def feasible(state, action):
    return action % 2 == state % 2


def near_action(state, epsilon):
    if epsilon <= 0:
        raise ValueError("positive epsilon is required; exact maximizer need not exist")
    # 1 - a/(a+1) = 1/(a+1), with a rounded to the state's legal parity.
    n = epsilon.denominator // epsilon.numerator + 1
    return n + ((state - n) % 2)


class AdvancedBeliefScopeTests(unittest.TestCase):
    def test_measurable_selector_is_explicit_not_pointwise_choice(self):
        # On this discrete observed state space the preimages are explicit subsets.
        states = range(7)
        policy = {b: near_action(b, Q(1, 17)) for b in states}
        for action in set(policy.values()):
            fiber = {b for b in states if policy[b] == action}
            self.assertTrue(all(feasible(b, action) for b in fiber))
        self.assertNotEqual(policy[0], policy[1])

    def test_supremum_is_not_mislabeled_attained(self):
        for a in (0, 1, 2, 100, 10**12):
            self.assertEqual(1 - score(a), Q(1, a + 1))
            self.assertGreater(1 - score(a), 0)
        with self.assertRaisesRegex(ValueError, "exact maximizer"):
            near_action(0, Q(0))

    def test_pointwise_feasibility_includes_null_observation_states(self):
        # State one has probability zero but remains part of the declared policy domain.
        initial = {0: Q(1), 1: Q(0)}
        invalid = {0: 2, 1: 2}
        self.assertTrue(all(feasible(b, invalid[b]) for b, p in initial.items() if p > 0))
        self.assertFalse(all(feasible(b, invalid[b]) for b in initial))
        actual = {b: near_action(b, Q(1, 9)) for b in initial}
        self.assertTrue(all(feasible(b, actual[b]) for b in initial))

    def test_measurability_does_not_assert_weak_continuity(self):
        # The measurable deterministic threshold kernel jumps at zero.
        transition = lambda x: int(x >= 0)
        self.assertEqual(transition(Q(0)), 1)
        self.assertEqual(transition(-Q(1, 10**12)), 0)

    def test_positive_epsilon_full_menu_gap_formula(self):
        for epsilon in (Q(1), Q(1, 2), Q(1, 17), Q(3, 101)):
            for state in range(6):
                a = near_action(state, epsilon)
                self.assertTrue(feasible(state, a))
                self.assertLess(1 - score(a), epsilon)

    def test_actual_finite_horizon_return_error(self):
        # Survive n actual Bernoulli transitions, then score terminal survival.
        # Supremum one is approached but no finite action attains it.
        epsilon = Q(1, 13)
        a = near_action(0, epsilon)
        p = score(a)
        for horizon in range(12):
            actual_return = p**horizon
            self.assertLessEqual(1 - actual_return, horizon * epsilon)
            self.assertEqual(actual_return, (1 - Q(1, a + 1))**horizon)


if __name__ == "__main__":
    unittest.main()
