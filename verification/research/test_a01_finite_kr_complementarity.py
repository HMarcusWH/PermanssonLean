"""M-07 independent exact arithmetic; compiler evidence is separate."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import unittest

FIXTURE = Path(__file__).with_name("a01_finite_kr_fixture.json")


def vector(xs):
    return tuple(map(F, xs))


def matrix(xs):
    return tuple(vector(x) for x in xs)


def marginals(g):
    return tuple(map(sum, g)), tuple(map(sum, zip(*g)))


def feasible(g, p, q):
    return (len(g) == len(p) and all(len(r) == len(q) for r in g)
            and all(x >= 0 for r in g for x in r) and marginals(g) == (p, q))


def admissible(f, d):
    return all(abs(f[i]-f[j]) <= d[i][j] for i,j in product(range(len(f)), repeat=2))


def cost(g, d):
    return sum(g[i][j]*d[i][j] for i,j in product(range(len(g)), repeat=2))


def dual(p, q, f):
    return sum((x-y)*v for x,y,v in zip(p,q,f))


def complementary(g, d, f):
    return all(g[i][j] == 0 or f[i]-f[j] == d[i][j]
               for i,j in product(range(len(g)), repeat=2))


class FiniteKRArithmetic(unittest.TestCase):
    def setUp(self):
        x = json.loads(FIXTURE.read_text(encoding="utf-8"))
        self.assertEqual(x["format"], "Permansson.M07.FiniteKRFixture.v1")
        self.assertEqual(x["states"], [0,1])
        self.d = matrix(x["distance"])
        self.p, self.q, self.f = (vector(x[k]) for k in ("mu", "nu", "potential"))
        self.g, self.bad, self.wrong = (matrix(x[k]) for k in ("optimal", "nonoptimal", "wrong_marginal"))
        self.excessive = vector(x["excessive"])
        self.optimum = F(x["expected_optimum"])

    def test_literal_subject(self):
        self.assertEqual(self.d, ((0,3),(3,0)))
        self.assertEqual(self.p, (F(3,4),F(1,4)))
        self.assertEqual(self.q, (F(1,4),F(3,4)))
        self.assertEqual(self.f, (0,-3))
        self.assertEqual(self.g, ((F(1,4),F(1,2)),(0,F(1,4))))
        self.assertEqual(self.bad, ((0,F(3,4)),(F(1,4),0)))
        self.assertEqual(self.optimum, F(3,2))
        for p in (self.p,self.q):
            self.assertEqual(sum(p),1)
            self.assertTrue(all(x >= 0 for x in p))
        for i,j,k in product(range(2),repeat=3):
            self.assertLessEqual(self.d[i][j],self.d[i][k]+self.d[k][j])

    def test_literal_primal_and_dual(self):
        self.assertTrue(feasible(self.g,self.p,self.q))
        self.assertTrue(admissible(self.f,self.d))
        self.assertEqual(self.f[0],0)
        self.assertEqual(cost(self.g,self.d),self.optimum)
        self.assertEqual(dual(self.p,self.q,self.f),self.optimum)
        self.assertTrue(complementary(self.g,self.d,self.f))

    def test_normalization_and_orientation(self):
        shifted=tuple(x+F(19,7) for x in self.f)
        reversed_f=tuple(-x for x in self.f)
        self.assertTrue(admissible(shifted,self.d))
        self.assertEqual(dual(self.p,self.q,shifted),self.optimum)
        self.assertEqual(dual(self.p,self.q,reversed_f),-self.optimum)
        self.assertFalse(complementary(self.g,self.d,reversed_f))
        self.assertFalse(admissible(self.excessive,self.d))

    def test_feasible_nonoptimal_and_wrong_marginal(self):
        self.assertTrue(feasible(self.bad,self.p,self.q))
        self.assertEqual(cost(self.bad,self.d),3)
        self.assertFalse(complementary(self.bad,self.d,self.f))
        self.assertFalse(feasible(self.wrong,self.p,self.q))
        self.assertNotEqual(cost(self.bad,self.d),dual(self.p,self.q,self.f))

    def test_gap_identity_for_whole_rational_grid(self):
        for k in range(65):
            t=F(k,256)
            g=((t,F(3,4)-t),(F(1,4)-t,t))
            self.assertTrue(feasible(g,self.p,self.q))
            for m in range(-12,13):
                f=(F(0),F(m,4))
                self.assertTrue(admissible(f,self.d))
                terms=[g[i][j]*(self.d[i][j]-f[i]+f[j]) for i,j in product(range(2),repeat=2)]
                self.assertTrue(all(v >= 0 for v in terms))
                self.assertEqual(sum(terms),cost(g,self.d)-dual(self.p,self.q,f))
                self.assertEqual(sum(terms)==0,complementary(g,self.d,f))
            self.assertEqual(cost(g,self.d),3-6*t)
            self.assertGreaterEqual(cost(g,self.d),self.optimum)

    def test_wrong_norm_one_class(self):
        self.assertGreater(max(abs(x) for x in self.f),1)
        # For this exact pair, dual = (f[0]-f[1])/2 <= 1 on the unit box.
        self.assertEqual(max(dual(self.p,self.q,f) for f in product((-1,1),repeat=2)),1)
        self.assertGreater(self.optimum,1)

    def test_equal_law_tied_normalized_potentials(self):
        g=((self.p[0],0),(0,self.p[1]))
        self.assertTrue(feasible(g,self.p,self.p))
        self.assertEqual(cost(g,self.d),0)
        other=tuple(-x for x in self.f)
        self.assertNotEqual(self.f,other)
        for f in (self.f,other,(0,0)):
            self.assertEqual(f[0],0)
            self.assertTrue(admissible(f,self.d))
            self.assertEqual(dual(self.p,self.p,f),0)
            self.assertTrue(complementary(g,self.d,f))


if __name__ == "__main__":
    unittest.main()
