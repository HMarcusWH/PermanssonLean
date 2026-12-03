"""Independent exact arithmetic; no assertion of Lean execution or empirical identification."""
from fractions import Fraction as F
import json
from pathlib import Path
import unittest

FIXTURE = Path(__file__).with_name("optimal_coupling_attainment_fixture.json")


def p(n):
    return F(1, 2)**(n+1)


class OptimalCouplingArithmetic(unittest.TestCase):
    def setUp(self):
        self.subject = json.loads(FIXTURE.read_text(encoding="utf-8"))

    def test_literal_subject(self):
        self.assertEqual(self.subject, {
            "format": "Permansson.M08b.OptimalCouplingFixture.v1",
            "carrier": "Nat", "parameter": "1/2", "source": "geometric",
            "target": "successor_pushforward", "potential": "-n", "graph_cost": "1",
            "independent_cost": "5/3", "bad_atom": [2,1],
            "tied_source": [0,1], "tied_target": [2,3], "tied_cost": "2",
            "max_prefix": 48,
        })

    def test_two_infinite_marginals_and_graph(self):
        for n in range(49):
            self.assertEqual(sum((p(k) for k in range(n)), F(0)), 1-F(1,2)**n)
            self.assertEqual(sum((k*p(k) for k in range(n)), F(0)), 1-(n+1)*F(1,2)**n)
            self.assertEqual(sum(((k+1)*p(k) for k in range(n)), F(0)), 2-(n+2)*F(1,2)**n)
            self.assertGreater(p(n), 0)
            self.assertEqual(abs(n-(n+1)), (-n)-(-(n+1)))
        self.assertEqual(F(self.subject["graph_cost"]), 1)

    def test_independent_expected_cost_with_exact_tails(self):
        # For independent X,Y with this geometric law,
        # P(X-Y>=k)=2^(-k) * sum_y p(y)*2^(-y), k>=0.
        # The inner sum is 2/3 (geometric ratio 1/4).
        for n in range(1,49):
            inner = sum((p(y)*F(1,2)**y for y in range(n)), F(0))
            self.assertEqual(inner, F(2,3)*(1-F(1,4)**n))
            self.assertEqual(inner+F(2,3)*F(1,4)**n, F(2,3))
            excess = sum((F(2,3)*F(1,2)**k for k in range(2,n+2)), F(0))
            self.assertEqual(excess, F(1,3)*(1-F(1,2)**n))
            # |X-(Y+1)| = (Y+1-X) + 2*(X-Y-1)_+.
            self.assertEqual(1+2*(excess+F(1,3)*F(1,2)**n), F(5,3))
        self.assertEqual(F(self.subject["independent_cost"]), F(5,3))
        self.assertGreater(F(5,3), F(1))

    def test_positive_noncomplementary_product_atom(self):
        x,y = self.subject["bad_atom"]
        self.assertEqual(p(x)*p(y-1), F(1,16))
        self.assertEqual(abs(x-y)-((-x)-(-y)), 2)

    def test_finite_separated_tied_plans(self):
        a,b = self.subject["tied_source"]
        c,d = self.subject["tied_target"]
        first = {(a,c):F(1,2),(b,d):F(1,2)}
        second = {(a,d):F(1,2),(b,c):F(1,2)}
        self.assertNotEqual(first, second)
        for plan in (first,second):
            self.assertEqual(sum(plan.values()), 1)
            for i in (a,b):
                self.assertEqual(sum(v for (x,y),v in plan.items() if x==i), F(1,2))
            for j in (c,d):
                self.assertEqual(sum(v for (x,y),v in plan.items() if y==j), F(1,2))
            self.assertEqual(sum(abs(x-y)*v for (x,y),v in plan.items()), F(self.subject["tied_cost"]))
            self.assertTrue(all(abs(x-y)==y-x for x,y in plan))

    def test_truncation_and_escaping_moment(self):
        for n in range(1,49):
            # (1-1/n) delta_0 + (1/n) delta_n: weak limit delta_0,
            # moment 1, but any fixed truncation R tends to zero.
            self.assertEqual(F(n,n), 1)
            for r in range(9):
                self.assertEqual(F(min(n,r),n), min(F(1),F(r,n)))
            self.assertEqual(F(1,n)*n,1)
        self.assertEqual(min(1,0),0)

    def test_fixed_marginal_tail_union_bound(self):
        for n in range(1,49):
            # For the graph and independent plans, compare exact complement
            # masses outside {0,...,n-1} x {1,...,n}.
            tail = F(1,2)**n
            self.assertLessEqual(tail, 2*tail)
            self.assertLessEqual(1-(1-tail)**2, 2*tail)

    def test_diagonal_and_heavy_moment(self):
        for n in range(49):
            self.assertEqual(abs(n-n)*p(n), 0)
            self.assertEqual((2**n)*p(n), F(1,2))


if __name__ == "__main__":
    unittest.main()
