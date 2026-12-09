"""Exact countermodels for the state-dependent deterministic-holding slice.

These finite rational checks distinguish physical time from tick number.  They
are separate from compilation of the general Lean path/measure theorems.
"""
from fractions import Fraction as Q
import unittest


def at_time(states, dwell, horizon):
    """Right-continuous event semantics, with a sufficient supplied prefix."""
    elapsed = Q(0)
    visited = [states[0]]
    for current, following in zip(states, states[1:]):
        wait = dwell[current]
        if wait <= 0:
            raise ValueError("physical dwell must be positive")
        elapsed += wait
        if elapsed > horizon:
            return visited[-1], tuple(visited)
        visited.append(following)
    raise ValueError("supplied prefix does not reach beyond the physical horizon")


class ExtendedClockScopeTests(unittest.TestCase):
    def test_changed_clock_is_not_common_clock(self):
        states = ("inside", "outside", "inside", "outside", "inside")
        fast = {"inside": Q(1), "outside": Q(1)}
        slow = {"inside": Q(2), "outside": Q(3)}
        self.assertEqual(at_time(states, fast, Q(3, 2))[0], "outside")
        self.assertEqual(at_time(states, slow, Q(3, 2))[0], "inside")

    def test_nonexplosion_requires_uniform_positive_dwell(self):
        # Positive summands alone can accumulate before time one.
        waits = [Q(1, 2 ** (k + 1)) for k in range(40)]
        self.assertTrue(all(w > 0 for w in waits))
        self.assertEqual(sum(waits), 1 - Q(1, 2**40))
        self.assertLess(sum(waits), 1)
        # The selected theorem instead charges a uniform physical lower bound.
        delta = Q(1, 7)
        self.assertGreater((15 + 1) * delta, 2)

    def test_sampled_endpoint_is_not_through_time(self):
        endpoint, visited = at_time((1, 0, 1, 0, 1), {0: Q(1), 1: Q(1)}, Q(5, 2))
        self.assertEqual(endpoint, 1)
        self.assertFalse(all(s == 1 for s in visited))

    def test_state_dependent_dwell_law_is_not_tick_frequency(self):
        # Equal alternating tick frequencies give unequal physical occupation.
        dwell = {0: Q(1), 1: Q(3)}
        cycle = (0, 1)
        self.assertEqual(Q(cycle.count(1), len(cycle)), Q(1, 2))
        physical_share = dwell[1] / (dwell[0] + dwell[1])
        self.assertEqual(physical_share, Q(3, 4))
        self.assertNotEqual(physical_share, Q(1, 2))

    def test_boundary_jump_is_included(self):
        endpoint, visited = at_time((1, 0, 1), {0: Q(2), 1: Q(1)}, Q(1))
        self.assertEqual(endpoint, 0)
        self.assertEqual(visited, (1, 0))

    def test_retention_is_antitone_under_faster_arrivals(self):
        states = (1, 1, 0, 1, 1, 0)
        fast = {0: Q(1), 1: Q(1)}
        slow = {0: Q(2), 1: Q(2)}
        for t in (Q(0), Q(1), Q(3, 2), Q(2), Q(5, 2), Q(3)):
            _, vf = at_time(states, fast, t)
            _, vs = at_time(states, slow, t)
            self.assertLessEqual(int(all(v == 1 for v in vf)), int(all(v == 1 for v in vs)))

    def test_zero_dwell_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "positive"):
            at_time((0, 1), {0: Q(0), 1: Q(1)}, Q(0))

    def test_arrival_error_accumulates_physical_dwell_changes(self):
        states = (0, 1, 0, 0, 1)
        left = {0: Q(1), 1: Q(3, 2)}
        right = {0: Q(5, 4), 1: Q(4, 3)}
        epsilon = Q(1, 4)
        for n in range(len(states)):
            a = sum(left[s] for s in states[:n + 1])
            b = sum(right[s] for s in states[:n + 1])
            self.assertLessEqual(abs(a - b), (n + 1) * epsilon)

    def test_first_exit_matches_actual_arrival_boundary(self):
        states = (1, 1, 0, 1)
        dwell = {0: Q(1), 1: Q(3, 2)}
        for t in (Q(0), Q(5, 2), Q(3), Q(7, 2)):
            _, visited = at_time(states, dwell, t)
            self.assertEqual(all(s == 1 for s in visited), t < 3)


if __name__ == "__main__":
    unittest.main()
