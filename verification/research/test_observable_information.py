"""Discriminators for the information actually available to a policy and its filter."""
from dataclasses import replace
from fractions import Fraction as Q
import unittest

from test_composition_belief_feasibility import FiniteProblem, analyze, exhaustive, fixture
from history_lean_probe import verify


def guess(reveal=False):
    """Two equiprobable hidden bits, two guesses, then win or lose."""
    def point(index):
        return tuple(Q(i == index) for i in range(4))

    transitions = tuple(tuple(point(i) for i in targets)
                        for targets in ((2, 3, 2, 3), (3, 2, 2, 3)))
    sensor = tuple((Q(0), Q(1)) if reveal and i == 1 else (Q(1), Q(0)) for i in range(4))
    return FiniteProblem((Q(1,2), Q(1,2), Q(0), Q(0)), transitions, sensor,
                         ((0,1),)*4, (Q(0), Q(0), Q(1), Q(0)), 1)


class InformationControls(unittest.TestCase):
    def test_future_hidden_information_read(self):
        for reveal, expected in ((False, Q(1,2)), (True, Q(1))):
            problem = guess(reveal)
            result = analyze(problem)
            self.assertEqual((result["optimum"], result["blind"]), exhaustive(problem))
            self.assertEqual((result["optimum"], result["blind"]), (expected, Q(1,2)))

    def test_wrong_initial_observation_or_terminal_index(self):
        problem = guess(True)
        self.assertEqual(analyze(replace(problem, horizon=0))["optimum"], 0)
        self.assertEqual(analyze(problem)["optimum"], 1)
        self.assertEqual(analyze(guess(False))["optimum"], Q(1,2))

    def test_nonnegative_unnormalized_forward_mass(self):
        problem = guess(True)
        result = analyze(problem)
        self.assertEqual(result["branch_masses"], (Q(1,2), Q(1,2)))
        self.assertEqual(sum(result["branch_masses"]), 1)
        with self.assertRaises(ValueError):
            replace(problem, likelihood=((-Q(1,2), Q(3,2)), *problem.likelihood[1:]))

    def test_observation_enters_u_when_contract_says_held_fixed(self):
        # A revealing sensor affects the observer. Both physical kernels and every
        # blind return are identical under these two sensor choices.
        a, b = guess(False), guess(True)
        self.assertEqual(a.rows, b.rows)
        self.assertEqual(analyze(a)["blind"], analyze(b)["blind"])
        self.assertNotEqual(analyze(a)["optimum"], analyze(b)["optimum"])

    def test_no_blind_policy_vs_zero_value(self):
        revealing = fixture(reveal=True, mixed=True, reward=0)
        result = analyze(revealing)
        self.assertEqual(result["optimum"], 0)
        self.assertIsNone(result["blind"])
        self.assertIsNone(result["gain"])
        self.assertEqual(analyze(replace(revealing, menus=((0,1),)*3))["blind"], 0)

    def test_action_ties(self):
        problem = guess(False)
        alternatives = []
        for a in range(2):
            constrained = replace(problem, menus=((a,),)*4)
            alternatives.append(analyze(constrained)["optimum"])
        self.assertEqual(alternatives, [Q(1,2), Q(1,2)])
        self.assertEqual(analyze(problem)["optimum"], max(alternatives))

    def test_null_singleton_exception_and_continuity(self):
        ns = "PermanssonResearch.PartialObservation.ObservationExceptions"
        verify(self, [ns], [ns+"."+d for d in (
            "supported_null_point", "agreement_depends_on_sensor", "pointwise_promotion_false",
            "measurable_exceptional", "measurable_version_not_continuous")])
