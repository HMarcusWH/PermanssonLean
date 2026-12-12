"""Finite semantic negatives for the six later Q/M claims in I24.

Each mutation changes a premise or numerical conclusion of a matched
example. These exact arithmetic checks supply finite counterexamples to
weaker contracts. Kernel compilation and independent review are separate.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import unittest

from verification.research import test_next05_kernel_exact as fixture


def dominated(left, right):
    return all(0 <= a <= b for a, b in zip(left, right, strict=True))


def budget(beta, eta, epsilon=0):
    """Sum the normalized discounted defects for constant row loss."""
    return 1 - (1 - epsilon) * (1 - beta) / (1 - beta * (1 - eta))


class CanonicalDiscount(unittest.TestCase):
    def test_q1_missing_initial_or_row_domination(self):
        # Identity compression, singleton strategy, action = next world.
        # With score x on {0,1}, p[n+1] = a + (b-a)*p[n]. Sum from n=0.
        def score(start, rows, beta):
            a, b = (row[1] for row in rows)
            return ((1 - beta) * start[1] + beta * a) / (1 - beta * (b - a))

        zero, one = (1, 0), (0, 1)
        identity = (zero, one)
        send_zero, send_one = (zero, zero), (one, one)

        def check(mu, nu, xi, fine, coarse, retained, beta, eta, missing, expected):
            # The historical Q1 witness xi is a probability. The later
            # subprobability extension permits a different initial charge.
            for law in (mu, nu, xi, *fine, *coarse):
                self.assertEqual(sum(law), 1)
                self.assertGreaterEqual(min(law), 0)
            premises = {
                "hξμ": dominated(xi, mu),
                "hξν": dominated(xi, nu),
                "hRK": all(dominated(r, k) for r, k in zip(retained, fine, strict=True)),
                "hproj": all(dominated(r, k) for r, k in zip(retained, coarse, strict=True)),
                "hmass": all(sum(r) >= 1 - eta for r in retained),
            }
            self.assertEqual({k for k, holds in premises.items() if not holds}, missing)
            gap = abs(score(mu, fine, beta) - score(nu, coarse, beta))
            self.assertEqual(gap, expected)
            if missing:
                self.assertGreater(gap, budget(beta, eta))
            else:
                self.assertEqual(gap, budget(beta, eta))

        check(zero, zero, zero, identity, identity, identity, F(0), 0, set(), 0)
        for xi, dropped in ((one, "hξμ"), (zero, "hξν")):
            check(zero, one, xi, identity, identity, identity, F(0), 0, {dropped}, 1)
        empty = ((0, 0), (0, 0))
        beta = F(2, 3)
        check(zero, zero, zero, send_zero, send_one, empty, beta, 1, set(), beta)
        for rows, dropped in ((send_one, "hRK"), (send_zero, "hproj"), (empty, "hmass")):
            check(zero, zero, zero, send_zero, send_one, rows, beta, 0, {dropped}, beta)

    def test_q2_incomplete_image_or_one_arm_budget(self):
        # World = action in each arm. From A,B reach absorbing F,T in
        # at most two steps. The score is the indicator of T.
        beta = F(1, 2)
        starts = (0, 1)

        def kernel(a, b):
            return ((0, 0, 1 - a, a), (0, 0, 1 - b, b), (0, 0, 1, 0), (0, 0, 0, 1))

        def value(rows, y):
            at_two = sum(w * rows[z][3] for z, w in enumerate(rows[y]))
            return (1 - beta) * beta * rows[y][3] + beta**2 * at_two

        def margin(base, treated, domain):
            return min(abs(value(treated, y) - value(base, y)) for y in domain)

        def cap(fine, coarse):
            common = []
            for p, q in zip(fine, coarse, strict=True):
                self.assertEqual((sum(p), sum(q)), (1, 1))
                row = tuple(map(min, p, q))
                self.assertTrue(dominated(row, p) and dominated(row, q))
                common.append(sum(row))
            bound = budget(beta, 1 - min(common))
            for y in starts:
                self.assertLessEqual(abs(value(fine, y) - value(coarse, y)), bound)
            return bound

        base, treated = kernel(0, 0), kernel(F(1, 4), 1)
        self.assertEqual(cap(base, base) + cap(treated, treated), 0)
        full = margin(base, treated, starts)
        omitted = margin(base, treated, (1,))
        self.assertEqual((full, omitted), (F(1, 8), F(1, 2)))
        self.assertGreater(omitted - full, 0)

        fine = (base, kernel(1, 1))
        coarse = (kernel(F(1, 4), F(1, 4)), kernel(F(3, 4), F(3, 4)))
        bounds = [cap(p, q) for p, q in zip(fine, coarse, strict=True)]
        gap = abs(margin(*fine, starts) - margin(*coarse, starts))
        self.assertEqual((gap, bounds), (F(1, 4), [F(1, 5)] * 2))
        self.assertGreater(gap, max(bounds))
        self.assertLessEqual(gap, sum(bounds))

        # With B1={A}, the two treated kernels agree at A but differ
        # at B, which is reached with certainty after one transition.
        first = ((0, 1, 0, 0),)
        k, l = first + fine[1][1:], first + base[1:]
        self.assertEqual(k[0], l[0])
        hidden = abs(margin(base, k, (0,)) - margin(base, l, (0,)))
        self.assertEqual((hidden, cap(k, l)), (F(1, 4), F(1, 2)))
        self.assertGreater(hidden, budget(beta, 0))

    def test_q3_wrong_literal_or_nonintertwining_source(self):
        beta, eps, eta = F(1, 3), F(1, 5), F(1, 4)
        # Evaluate the literal infinite sum by splitting off its first
        # terms and summing each remaining geometric tail exactly.
        partial = F(0)
        for n in range(1, 9):
            partial += (1 - beta) * beta**(n - 1) * (1 - (1 - eps) * (1 - eta)**(n - 1))
            ratio = beta * (1 - eta)
            tail = beta**n - (1 - eps) * (1 - beta) * ratio**n / (1 - ratio)
            self.assertEqual(partial + tail, F(13, 45))
            self.assertNotEqual(partial + tail, F(14, 45))

        # Drop a strategy bit which toggles at each step. The physical
        # world copies the action. R = fine must project to the coarse row.
        coarse = ((F(3, 4), F(1, 4)), (F(1, 3), F(2, 3)))
        fine = {(s, x): {(1 - s, a): w for a, w in enumerate(coarse[x])}
                for s, x in product(range(2), repeat=2)}

        def violations():
            gaps = {}
            for y, row in fine.items():
                self.assertEqual(sum(row.values()), 1)
                self.assertGreaterEqual(min(row.values()), 0)
                pushed = tuple(sum(v for (_, a), v in row.items() if a == x) for x in range(2))
                if not dominated(pushed, coarse[y[1]]):
                    gaps[y] = abs(pushed[1] - coarse[y[1]][1])
            return gaps

        self.assertEqual(violations(), {})
        fine[1, 0] = {(0, 0): F(1, 2), (0, 1): F(1, 2)}
        self.assertEqual(violations(), {(1, 0): F(1, 4)})


# FiniteProduct coordinates (common, private 0, private 1, world) and
# the corresponding nested binary game state. Mechanisms replace both
# action and private update. The common update and physical law stay fixed.
STATES, ACTIONS, BITS = fixture.STATES, fixture.ACTIONS, fixture.BITS
PROTOCOLS = tuple(product(("open", "closed"), range(2)))


def encode(y):
    c, h, k, x = y
    return ((c, (h, k)), x)


def mechanism(action, update):
    return (lambda y, a: fixture.bern(a, action),
            lambda y, a, x, v: fixture.bern(v, update))


BASE = ((fixture.act0, fixture.priv0), (fixture.act1, fixture.priv1))
ANCHOR = (mechanism(F(1, 3), F(1, 5)), mechanism(F(4, 5), F(4, 7)))
REPLACE = (mechanism(F(2, 3), F(7, 8)), mechanism(F(2, 3), F(5, 9)))


def source_rows(protocol, i):
    """Update the source component family, then expand actions first."""
    parts = list(ANCHOR if protocol == "open" else BASE)
    if protocol != "base":
        parts[i] = REPLACE[i]
    (act0, priv0), (act1, priv1) = parts
    rows = {}
    for y in STATES:
        row = defaultdict(F)
        for a, x in product(ACTIONS, BITS):
            mass = act0(y, a[0]) * act1(y, a[1]) * fixture.world(y, a, x)
            for c, h, k in product(BITS, repeat=3):
                row[c, h, k, x] += (mass * fixture.common(y, a, x, c)
                                    * priv0(y, a, x, h) * priv1(y, a, x, k))
        rows[y] = dict(row)
    return rows


def binary_rows(protocol, i, *, wrong_world=False):
    """Select the binary players directly and evaluate next states first."""
    players = {
        ("base", 0): BASE,
        ("open", 0): (REPLACE[0], ANCHOR[1]),
        ("open", 1): (ANCHOR[0], REPLACE[1]),
        ("closed", 0): (REPLACE[0], BASE[1]),
        ("closed", 1): (BASE[0], REPLACE[1]),
    }
    (act0, priv0), (act1, priv1) = players[protocol, i]
    rows = {}
    for y in STATES:
        row = {}
        for z in map(encode, STATES):
            ((c, (h, k)), x) = z
            row[z] = sum(act0(y, a[0]) * act1(y, a[1])
                         * fixture.world(y, a[::-1] if wrong_world else a, x)
                         * fixture.common(y, a, x, c)
                         * priv0(y, a, x, h) * priv1(y, a, x, k) for a in ACTIONS)
        rows[encode(y)] = row
    return rows


class MatchedTransport(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        choices = (("base", 0), *PROTOCOLS)
        cls.source = {p: source_rows(*p) for p in choices}
        cls.binary = {p: binary_rows(*p) for p in choices}

    def test_m1_wrong_opponent_or_correlated_actions(self):
        self.assertEqual(self.source["base", 0], {y: fixture.original(y) for y in STATES})
        for choice, kernel in self.source.items():
            for y, row in kernel.items():
                self.assertEqual(sum(row.values()), 1)
                self.assertGreater(min(row.values()), 0)
                self.assertEqual({encode(z): w for z, w in row.items()},
                                 self.binary[choice][encode(y)])
        for i in range(2):
            # Replace only the opponent anchor with its baseline mechanism.
            wrong = self.binary["closed", i]
            self.assertEqual(sum(self.source["open", i][y][z] != wrong[encode(y)][encode(z)]
                                 for y, z in product(STATES, repeat=2)), 256)

        # Both fair marginals survive hidden correlation, agreement does not.
        independent = {a: F(1, 4) for a in ACTIONS}
        correlated = {a: F(int(a[0] == a[1]), 2) for a in ACTIONS}
        for law in (independent, correlated):
            self.assertEqual(sum(law.values()), 1)
            for i in range(2):
                self.assertEqual(sum(p for a, p in law.items() if a[i]), F(1, 2))
        self.assertEqual([sum(p for a, p in law.items() if a[0] == a[1])
                          for law in (independent, correlated)], [F(1, 2), 1])

    def test_m2_dirac_substitution_or_missing_minimizer(self):
        starts = (STATES[0], STATES[-1])
        mu = dict(zip(starts, (F(2, 7), F(5, 7)), strict=True))
        nu = {encode(y): w for y, w in mu.items()}
        dirac = {encode(starts[0]): F(1)}

        def paths(initial, rows):
            return {(y, z, t): w * p * q for y, w in initial.items()
                    for z, p in rows[y].items() for t, q in rows[z].items()}

        def effect(kernels, choice, y):
            # Property = probability of world true at time 1.
            def value(row):
                return sum(w for z, w in row.items() if z[-1])
            return abs(value(kernels[choice][y]) - value(kernels["base", 0][y]))

        expected = (F(241, 12600), F(1, 252), F(47, 420), F(2, 105))
        for choice, minimum in zip(PROTOCOLS, expected, strict=True):
            actual = paths(nu, self.binary[choice])
            wrong = paths(dirac, self.binary[choice])
            self.assertEqual((len(actual), sum(actual.values()), sum(wrong.values())), (512, 1, 1))
            self.assertEqual({tuple(map(encode, path)): w
                              for path, w in paths(mu, self.source[choice]).items()}, actual)
            self.assertEqual([sum(w for p, w in law.items() if p[0] == encode(starts[1]))
                              for law in (actual, wrong)], [F(5, 7), 0])
            effects = {encode(y): effect(self.source, choice, y) for y in starts}
            mapped = {z: effect(self.binary, choice, z) for z in nu}
            self.assertEqual(effects, mapped)
            self.assertEqual(min(effects.values()), minimum)
            del mapped[min(mapped, key=mapped.get)]
            self.assertGreater(min(mapped.values()), minimum)

    def test_m3_changed_world_or_missing_swap_pullback(self):
        for choice in PROTOCOLS:
            wrong = binary_rows(*choice, wrong_world=True)
            for y, row in self.source[choice].items():
                self.assertEqual({encode(z): w for z, w in row.items()},
                                 self.binary[choice][encode(y)])
                self.assertEqual(sum(wrong[encode(y)].values()), 1)
                self.assertGreater(min(wrong[encode(y)].values()), 0)
            self.assertEqual(sum(self.source[choice][y][z] != wrong[encode(y)][encode(z)]
                                 for y, z in product(STATES, repeat=2)), 256)

        # Separate AsymmetricCommonSwapFixture. The private states are
        # singletons. Physical and common outputs both read action one.
        def swap(state):
            ((c, (h, k)), x) = state
            return ((c, (k, h)), x)

        def step(state, actions, *, pull_physical=False, pull_common=False):
            physical = actions[::-1] if pull_physical else actions
            common = actions[::-1] if pull_common else actions
            return ((common[0], state[0][1]), physical[0])

        lo, hi = (((b, (None, None)), b) for b in BITS)
        fair = {lo: F(1, 2), hi: F(1, 2)}
        live = (False, True)
        self.assertEqual(step(lo, live), lo)
        self.assertEqual(step(lo, live, pull_physical=True, pull_common=True), hi)
        for y in fair:
            target = swap(step(y, live))
            z, actions = swap(y), live[::-1]
            self.assertEqual(step(z, actions, pull_physical=True, pull_common=True), target)
            self.assertEqual(step(z, actions, pull_common=True), (lo[0], True))
            self.assertEqual(step(z, actions, pull_physical=True), (hi[0], False))
        self.assertEqual({swap(y): p for y, p in fair.items()}, fair)
        self.assertNotEqual(fair, {lo: F(1)})


if __name__ == "__main__":
    unittest.main()
