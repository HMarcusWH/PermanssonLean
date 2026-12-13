"""Finite case-specific checks for I24. These do not grant independent acceptance.

Each calculation uses exact probabilities and preserves the unchanged
hypotheses of its counterexample. Compiler controls remain separate.
"""
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from runpy import run_path
import sys
import unittest
from unittest.mock import patch

from verification.research import test_next03_dependent_three_stage as stages
from verification.research import x1_commons as x1
from verification.research.x1_normalized_literal_data import FLAGS, read_certificate

ROOT = Path(__file__).resolve().parents[2]
CERT = ROOT / "research/paper_closures/spec/certificates/x1_exact_tables.json"


class LiteralTerminalTables(unittest.TestCase):
    """Check the committed values against the sealed specification's independent DP."""

    @classmethod
    def setUpClass(cls):
        verification = CERT.parents[1] / "verification"
        # Load scripts by path without adding bytecode to the sealed spec.
        cls.check = staticmethod(run_path(str(verification / "exact_checks.py"))["validate_candidate_tables"])
        cls.data = run_path(str(verification / "validate_spec.py"))["strict_json"](CERT)

    def test_x02_literal_initial_and_successor_equations(self):
        self.assertTrue(self.check(self.data))
        rows = [model["values"] for model in self.data["models"].values()]
        self.assertEqual(sum(len(v[0]) for v in rows), 144)
        self.assertEqual(sum(len(row) for v in rows for row in v[1:]), 432)

    def test_x02_unchanged_inputs_reject_bad_initial_and_successor_cells(self):
        for model, horizon, state, reason in (
                ("E/baseline", 0, 0, "E_INITIAL_SCORE"), ("L/joint", 3, 17, "E_DP_EQUATION")):
            bad = deepcopy(self.data)
            row = bad["models"][model]["values"][horizon]
            row[state] = "1" if F(row[state]) == 0 else "0"
            with self.subTest(model=model), self.assertRaisesRegex(ValueError, "^" + reason + "$"):
                self.check(bad)

    def test_x03_literal_effects_minima_and_all_attainers(self):
        self.assertTrue(self.check(self.data))
        margins = self.data["margins"]
        self.assertEqual(len(margins), 6)
        self.assertEqual(sum(len(m["rows"]) for m in margins.values()), 54)
        for key, record in margins.items():
            effects = [(r["state"], abs(F(r["intervened"]) - F(r["baseline"]))) for r in record["rows"]]
            minimum = min(e for _, e in effects)
            self.assertEqual(F(record["infimum"]), minimum, key)
            self.assertEqual(record["attainers"], [s for s, e in effects if e == minimum], key)

    def test_x04_equal_minimum_does_not_authorize_lost_tied_start(self):
        bad = deepcopy(self.data)
        record = bad["margins"]["E/action"]
        record["rows"].pop()
        record["attainers"].pop()
        self.assertEqual(min(F(r["absolute_effect"]) for r in record["rows"]), F(record["infimum"]))
        with self.assertRaisesRegex(ValueError, "^E_COMPARISON_STARTS$"):
            self.check(bad)


class StationaryReports(unittest.TestCase):
    def test_c11_02_replace_bottom_class_by_transient_state(self):
        # The original standalone C11 scripts import each other as siblings.
        # Scope the discovery path to the import when running a dotted test ID.
        with patch.object(sys, "path", [str(Path(__file__).resolve().parent), *sys.path]):
            from c11_stationary_execution import execute, StationaryError
            from c11_verify_stationary import verify_report
        report = execute({"n": 3, "matrix": [["0", "1/3", "2/3"], ["0", "1", "0"], ["0", "0", "1"]],
                          "descriptor": [False, True, False]})
        self.assertTrue(verify_report(report))
        self.assertEqual([c["states"] for c in report["classes"]], [[1], [2]])
        # Preserve the number of classes, order, all-state vector length and
        # descriptor share of the replacement. Only a genuine bottom class is admissible.
        report["classes"][0] = {"states": [0], "stationary": ["1", "0", "0"], "true_share": "0"}
        with self.assertRaisesRegex(StationaryError, "^wrong/missing/extra or reordered class$"):
            verify_report(report)


class InterventionAtoms(unittest.TestCase):
    def test_x01_all_eight_kernels_match_complete_rows(self):
        tables = read_certificate(CERT.read_bytes())
        for (learner, restrain, reset), name in FLAGS.items():
            matrix = x1.kernel("L" if learner else "E", restrain, reset)
            actual = tuple(tuple(matrix[y].get(z, 0) for z in x1.STATES) for y in x1.STATES)
            self.assertEqual(actual, tables[name], name)

    def test_x01_normalized_substitution_changes_the_same_row(self):
        y = ((0, 0), False)
        actual = x1.kernel("E")[y]
        row = tuple(actual.get(z, 0) for z in x1.STATES)
        self.assertEqual(row, read_certificate(CERT.read_bytes())["E/baseline"][0])
        self.assertEqual(row, (F(3, 4), F(1, 4)) + (0,) * 16)
        wrong = (F(1, 2), F(1, 2)) + row[2:]
        self.assertEqual(sum(wrong), 1)
        self.assertGreaterEqual(min(wrong), 0)
        self.assertEqual([i for i in range(18) if wrong[i] != row[i]], [0, 1])

    def test_x05_learner_reset_changes_only_next_memory(self):
        y = ((0, 0), True)
        row = x1.kernel("L", reset=True)[y]
        self.assertEqual(row, {((1, 1), True): F(7, 8), ((1, 1), False): F(1, 8)})
        baseline = x1.kernel("L")[y]
        self.assertEqual(sum(p for (_, x), p in baseline.items() if x), F(7, 8))

    def test_x05_wrong_world_reset_timing_or_component(self):
        # Keep the learner and alpha/P rows fixed. Only U reads the new world.
        y = ((1, 1), True)
        wrong = {}
        for a, pa in x1.action_law("L", y).items():
            for x, px in x1.world(y, a).items():
                z = (x1.update("L", (y[0], x), a), x)
                wrong[z] = wrong.get(z, 0) + pa * px
        self.assertEqual(sum(wrong.values()), 1)
        atom = ((2, 0), False)
        self.assertEqual(x1.kernel("L")[y].get(atom, 0), 0)
        self.assertEqual(wrong[atom], F(7, 80))
        # From initial (0,0), resetting before alpha changes the extraction
        # rates from 1/20 to 1/2. Swapping the labels forces action (0,0).
        start = ((0, 0), True)
        target = ((1, 1), True)
        reset = x1.kernel("L", reset=True)
        self.assertEqual((reset[start][target], reset[y][target],
                          x1.kernel("L", restrain=True)[start][target]),
                         (F(7, 8), F(13, 20), F(9, 10)))


class SequentialDefects(unittest.TestCase):
    def test_q03_unconditional_independence_loses_retained_mass(self):
        # Multiplying the *conditional* success factors is exact here.
        # Multiplying the observed marginals (or using an additive union
        # bound as an equality) makes a different prediction.
        law = {w: stages.law(w) for w in stages.HISTORY}
        marginals = tuple(sum(p for w, p in law.items() if w[i]) for i in range(3))
        self.assertEqual(marginals, (F(9, 10), F(18, 25), F(27, 50)))
        actual = law[True, True, True]
        self.assertEqual(actual, F(9, 10) * F(4, 5) * F(3, 4))
        self.assertNotEqual(actual, marginals[0] * marginals[1] * marginals[2])
        self.assertGreater(actual, 1 - F(1, 10) - F(1, 5) - F(1, 4))

    def two_step_margin(self, treated_visits):
        # Tranche 10 Q-04. The strategic bit is preserved. Baseline is
        # identity, treated sets the world to True, its approximation flips it.
        def step(y, treated, approximate):
            s, x = y
            return (s, (not x if approximate else True) if treated else x)

        effects = {False: [], True: []}
        charges = []
        for s in (False, True):
            start = (s, False)
            for approx in effects:
                def terminal(treated):
                    return int(step(step(start, treated, approx), treated, approx)[1])
                effects[approx].append(abs(terminal(True) - terminal(False)))
            first = step(start, treated_visits, False)
            charges.append(sum(step(y, True, False) != step(y, True, True)
                               for y in (start, first)))
        self.assertEqual(effects, {False: [1, 1], True: [0, 0]})
        self.assertEqual(charges[0], charges[1])
        return min(effects[False]), min(effects[True]), max(charges)

    def test_q04_treated_path_pays_the_only_defect(self):
        self.assertEqual(self.two_step_margin(True), (1, 0, 1))

    def test_q04_baseline_visits_cannot_pay_treated_error(self):
        actual, reported, charge = self.two_step_margin(False)
        self.assertEqual(charge, 0)
        self.assertGreater(abs(actual - reported), charge)

    def test_q05_discounted_charge_for_tiny_leakage(self):
        # From a safe start, the prefix survival at n is (1-e)^n.
        e, beta = F(1, 10**6), F(1, 3)
        score = (1 - beta) / (1 - beta * (1 - e))
        self.assertEqual(score, (1 - beta) + beta * (1 - e) * score)
        self.assertEqual(1 - score, F(1, 2_000_001))

    def test_q05_small_row_tv_does_not_transfer_forever_survival(self):
        for e in (F(1, 100), F(1, 10**6)):
            exact, leaky = (1, 0), (1 - e, e)
            tv = sum(abs(a - b) for a, b in zip(exact, leaky)) / 2
            self.assertEqual(tv, e)
            # The safe singleton is closed only in the first chain. Already
            # the two-step event exceeds the one-row charge. Forever survival
            # obeys v = (1-e)*v, whose coefficient e is nonzero.
            self.assertEqual(exact[0], 1)
            self.assertGreater(exact[0]**2 - leaky[0]**2, tv)
            self.assertGreater(1 - leaky[0], 0)
            claimed_lower_bound = 1 - tv
            self.assertLess(leaky[0] * claimed_lower_bound, claimed_lower_bound)


class SafetyAndAdmission(unittest.TestCase):
    def test_d07_safe_prefixes_match_geometric_bellman_values(self):
        p = F(99, 100)
        rows = ((p, 1 - p), (0, 1))
        law = {(0,): F(1)}
        value = (1, 0)
        for n in range(9):
            self.assertEqual(sum(law.values()), 1)
            self.assertEqual(sum(w for path, w in law.items() if 1 not in path), p**n)
            self.assertEqual(value, (p**n, 0))
            law = {path + (z,): w * rows[path[-1]][z]
                   for path, w in law.items() for z in (0, 1)}
            value = (sum(rows[0][i] * value[i] for i in (0, 1)), 0)

    def test_d07_finite_survival_is_not_a_fixed_point(self):
        p = F(99, 100)
        # One admissible control. The outside value is zero, so the sole
        # solution to v = p*v + (1-p)*0 is zero when p < 1.
        self.assertGreater(1 - p, 0)
        for n in (1, 2, 100):
            finite = p**n
            self.assertEqual(finite - p * finite, finite / 100)
            self.assertGreater(finite - p * finite, 0)

    states = frozenset(product((False, True), repeat=2))
    q1 = (True, False)
    wide = (states, False)
    local = (frozenset({q1}), False)

    def raw_row(self, y, patches, update=False):
        action = next((v for region, v in patches if y in region), True)
        return {(not update, action): 1}

    def restricted_row(self, y, patches, update=False):
        # componentNames and restricted.allowed are independent of agreement
        # of overlapping patches. worldCopy fixes x' = action.
        if patches and update:
            raise ValueError("forbidden joint")
        for (a, v), (b, w) in product(patches, repeat=2):
            if a & b and v != w:
                raise ValueError("conflicting action")
        return self.raw_row(y, patches, update)

    def test_d08_admitted_overlap_and_update_rows(self):
        self.assertNotEqual(self.local[0], self.wide[0])
        self.assertEqual(self.local[0] & self.wide[0], {self.q1})
        for y in self.states:
            for patches in ((self.local, self.wide), (self.wide, self.local)):
                self.assertEqual(self.restricted_row(y, patches), {(True, False): 1})
            self.assertEqual(self.restricted_row(y, (), True), {(False, True): 1})

    def test_d08_illegal_and_conflicting_selections_have_no_certified_row(self):
        opposite = (self.local[0], True)
        pair = (self.local, opposite)
        self.assertNotEqual(self.raw_row(self.q1, pair), self.raw_row(self.q1, pair[::-1]))
        for y in self.states:
            with self.assertRaisesRegex(ValueError, "forbidden joint"):
                self.restricted_row(y, (self.wide,), True)
            # A normalized raw fold exists in either order. The pair fails
            # compatibility even when the current y is outside its overlap.
            for order in (pair, pair[::-1]):
                self.assertEqual(sum(self.raw_row(y, order).values()), 1)
                with self.assertRaisesRegex(ValueError, "conflicting action"):
                    self.restricted_row(y, order)


def score(p):
    return 1 - abs(p - F(2, 3))


class BooleanClassScores(unittest.TestCase):
    def periodic_true_share(self):
        rows = ((0, 1), (1, 0))
        mu = (F(1, 2), F(1, 2))
        self.assertEqual(tuple(sum(mu[i] * rows[i][j] for i in range(2)) for j in range(2)), mu)
        return mu[1]

    def test_n3_periodic_score_from_stationary_weights(self):
        self.assertEqual(score(self.periodic_true_share()), F(5, 6))

    def test_n3_stationary_mass_or_barycenter_is_not_the_score(self):
        # A periodic class with descriptor (false,true) has valid true
        # mass 1/2. Returning this mass unchanged is an evaluator error.
        mass = self.periodic_true_share()
        self.assertNotEqual(score(mass), mass)
        # From a transient point, enter two absorbing classes labelled
        # false and true with probabilities 1/3 and 2/3 respectively.
        rows = ((0, F(1, 3), F(2, 3)), (0, 1, 0), (0, 0, 1))
        for mu in rows:
            self.assertEqual(sum(mu), 1)
            self.assertEqual(tuple(sum(mu[i] * rows[i][j] for i in range(3)) for j in range(3)), mu)
        # State 2 alone is labelled true. The full stationary mixture
        # reached after one transition is valid but spans both classes.
        classwise = sum(rows[0][i] * score(rows[i][2]) for i in (1, 2))
        self.assertEqual((classwise, score(rows[0][2])), (F(5, 9), 1))

    def test_d09_shared_targets_keep_both_physical_classes(self):
        # C11.twoAbsorbing, constant-true descriptor, equal initial masses.
        rows = ((1, 0), (0, 1))
        classes = {i: tuple(j for j, p in enumerate(row) if p) for i, row in enumerate(rows)}
        self.assertEqual(classes, {0: (0,), 1: (1,)})
        labels = (True, True)
        shares = [sum(w * h for w, h in zip(row, labels)) for row in rows]
        self.assertEqual(shares, [1, 1])
        self.assertEqual(sum(F(1, 2) * score(p) for p in shares), F(2, 3))

    def test_d09_descriptor_key_collision_discards_class_mass(self):
        by_class = {0: (True, F(1, 2)), 1: (True, F(1, 2))}
        collapsed = {label: weight for label, weight in by_class.values()}
        self.assertEqual(sum(weight for label, weight in by_class.values()), 1)
        self.assertEqual(sum(collapsed.values()), F(1, 2))
        self.assertNotEqual(sum(w * score(label) for label, w in collapsed.items()), score(1))


class SingularCompatibility(unittest.TestCase):
    def test_e04_compatible_preimages_and_positive_block(self):
        # H = diag(1,0), b = (2,0), c = 5. All preimages give residual 1.
        for k in (-3, 0, 8):
            x = (2, k)
            self.assertEqual((x[0], 0), (2, 0))
            self.assertEqual(5 - (2 * x[0] + 0 * x[1]), 1)
            for v, t in product((-2, 0, 3), repeat=2):
                self.assertEqual(v*v + 4*t*v + 5*t*t, (v + t*x[0])**2 + t*t)

    def test_e04_missing_range_and_exceptional_cancellation(self):
        # H=0, b=1, c=7. The pseudoinverse is zero. A kernel vector
        # visible to b defeats the apparently positive scalar residual.
        h, pinv, b, c = 0, 0, 1, 7
        self.assertNotEqual(h * pinv * b, b)
        self.assertGreater(c - b * pinv * b, 0)
        v = -4
        self.assertEqual(v * h * v + 2 * b * v + c, -1)
        # Hp=0, bp=xp=0, Hm=1, bm=xm=1, n+=n-=1, D=identity,
        # a=1, d=0, Phi(z)=z. Both source equations hold on ker Hp.
        hp, hm, xp, xm, a, d = 0, 1, 0, 1, 1, 0
        bp, bm = hp * xp, hm * xm
        for z in (-1, 1):
            self.assertEqual(hp * z, 0)
            beta, phi, dz = bp * z, z, z
            self.assertEqual(hm * dz, beta * d + phi * a)
            self.assertEqual(bm * dz, beta + phi)
            gamma = 1 - xm * a
            self.assertEqual(gamma, 0)
            self.assertEqual(gamma * phi, 0)
            self.assertNotEqual(phi, 0)
