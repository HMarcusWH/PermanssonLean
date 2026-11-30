"""Independent exact finite-clock controls; no Lean execution is inferred."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import unittest

B = (False, True)
ONE, ZERO = F(1), F(0)


def coin(p):
    p = F(p)
    if not ZERO <= p <= ONE:
        raise ValueError("probability outside [0,1]")
    return {False: ONE - p, True: p}


def next_phase(rule, c, old, a1, a2, realized):
    return {"advance": lambda: True, "stall": lambda: c,
            "treated": lambda: c or a1, "own": lambda: c or a2,
            "outcome": lambda: c or realized, "old_world": lambda: c or old}[rule]()


def extend(law, kernel):
    result = defaultdict(F)
    for prefix, weight in law.items():
        for value, p in kernel(prefix).items():
            if weight and p:
                result[prefix + (value,)] += weight * p
    return dict(result)


def marked_row(state, rule, p1, p2, world):
    c, old = state
    law = extend({(): ONE}, lambda _: coin(p1(state)))
    law = extend(law, lambda _: coin(p2(state)))
    law = extend(law, lambda h: coin(world(state, *h)))
    return extend(law, lambda h: {next_phase(rule, c, old, *h): ONE})


def project_row(marks):
    row = defaultdict(F)
    for (_, _, realized, clock), weight in marks.items():
        row[clock, realized] += weight
    return dict(row)


def independent_row(state, rule, p1, p2, world):
    c, old = state
    # Direct product formula and clock indicator, not the staged history builder.
    row = {}
    for u, z in product(B, repeat=2):
        mass = sum((coin(p1(state))[a] * coin(p2(state))[b] *
                    coin(world(state, a, b))[z]
                    for a, b in product(B, repeat=2)
                    if u == next_phase(rule, c, old, a, b, z)), ZERO)
        if mass:
            row[u, z] = mass
    return row


def deterministic_row(state, rule, b=False, constant=False):
    return marked_row(state, rule, lambda _: int(b),
                      lambda s: int(s[0] and not constant), lambda _, a1, a2: int(a2))


def deterministic_path(rule, start, b=False, constant=False, steps=4):
    path = [start]
    for _ in range(steps):
        row = project_row(deterministic_row(path[-1], rule, b, constant))
        if len(row) != 1 or sum(row.values()) != ONE:
            raise ValueError("expected a deterministic normalized row")
        path.append(next(iter(row)))
    return path


class EndogenousClockExact(unittest.TestCase):
    def test_advancing_stalled_nonconstant_and_constant_schedule(self):
        start = (False, False)
        a, s = deterministic_path("advance", start), deterministic_path("stall", start)
        self.assertEqual(a[:3], [(False, False), (True, False), (True, True)])
        self.assertEqual(s, [start] * 5)
        self.assertNotEqual([x for c, x in a], [x for c, x in s])
        a = deterministic_path("advance", start, constant=True)
        s = deterministic_path("stall", start, constant=True)
        self.assertNotEqual(a, s)
        self.assertEqual([x for c, x in a], [x for c, x in s])

    def test_retained_clock_actual_treated_action(self):
        self.assertEqual(deterministic_row((False, False), "treated", False),
                         {(False, False, False, False): ONE})
        self.assertEqual(deterministic_row((False, False), "treated", True),
                         {(True, False, False, True): ONE})

    def test_realized_world_not_old_world(self):
        start = (False, True)
        self.assertEqual(deterministic_row(start, "outcome", True),
                         {(True, False, False, False): ONE})
        self.assertEqual(deterministic_row(start, "old_world", True),
                         {(True, False, False, True): ONE})

    def test_allowed_key_and_two_forbidden_coordinates(self):
        for c, a2 in product(B, repeat=2):
            self.assertEqual({next_phase("own", c, old, a1, a2, z)
                              for old, a1, z in product(B, repeat=3)}, {c or a2})
        self.assertNotEqual(next_phase("treated", False, False, False, False, False),
                            next_phase("treated", False, False, True, False, False))
        self.assertNotEqual(next_phase("outcome", False, False, False, False, False),
                            next_phase("outcome", False, False, False, False, True))

    def test_complete_stochastic_rows_against_direct_product(self):
        p1 = lambda s: F(1, 3) if s[1] else F(2, 5)
        p2 = lambda s: F(3, 4) if s[0] else F(1, 4)
        world = lambda s, a, b: F(2, 3) if a == b else F(1, 5)
        for state, rule in product(product(B, repeat=2),
                                   ("advance", "stall", "treated", "own", "outcome", "old_world")):
            with self.subTest(state=state, rule=rule):
                marks = marked_row(state, rule, p1, p2, world)
                self.assertEqual(sum(marks.values()), ONE)
                self.assertTrue(all(v >= ZERO for v in marks.values()))
                for a1, a2, z, c in marks:
                    self.assertEqual(c, next_phase(rule, *state, a1, a2, z))
                self.assertEqual(project_row(marks), independent_row(state, rule, p1, p2, world))

    def test_erased_clock_is_not_a_common_stationary_row(self):
        # Same old world coordinate but different retained phase.
        left = project_row(deterministic_row((False, False), "stall"))
        right = project_row(deterministic_row((True, False), "stall"))
        self.assertEqual(left, {(False, False): ONE})
        self.assertEqual(right, {(True, True): ONE})
        self.assertNotEqual({x: p for (c, x), p in left.items()},
                            {x: p for (c, x), p in right.items()})

    def test_invalid_probability_rejected(self):
        for p in (F(-1, 2), F(3, 2)):
            with self.assertRaises(ValueError):
                coin(p)


if __name__ == "__main__":
    unittest.main()
