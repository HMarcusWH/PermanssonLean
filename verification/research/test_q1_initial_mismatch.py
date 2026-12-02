"""Exact independent rational controls for M-06; no compiler claims."""
from fractions import Fraction as F
import json
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "verification/research/q1_initial_mismatch_fixture.json"
BASELINE = "4ba00f398718d4619eaa3cdc4dd42700ae772c5a"
MODULES = ["PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch","PermanssonResearch.Quotient.DiscountedLawFamilyMargin","PermanssonResearch.Quotient.DiscountedInitialMarginTransport","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture"]

def load():
    return json.loads(FIXTURE.read_text(encoding="utf-8"))

def vector(xs):
    return tuple(map(F, xs))

def step(p, K):
    return tuple(sum((p[i]*K[i][j] for i in range(len(p))), F(0))
                 for j in range(len(K[0])))

def evolve(p, K, n):
    for _ in range(n):
        p = step(p, K)
    return p

def tv(p, q):
    return sum((abs(a-b) for a,b in zip(p,q)), F(0))/2

def retained(epsilon, etas):
    value = 1-epsilon
    for eta in etas:
        if not 0 <= eta <= 1:
            raise ValueError("invalid row retention")
        value *= 1-eta
    return value

def budget(epsilon, eta, beta):
    if not (0 <= epsilon <= 1 and 0 <= eta <= 1 and 0 <= beta < 1):
        raise ValueError("invalid normalized discount inputs")
    return 1-(1-epsilon)*(1-beta)/(1-beta*(1-eta))

def common_ok(x, p, q):
    return (len(x)==len(p)==len(q) and all(0<=c<=a and c<=b
            for c,a,b in zip(x,p,q)))

def values(d, side):
    K0, KJ = (tuple(vector(r) for r in d["rows"][k])
              for k in ("baseline","intervention"))
    beta = F(d["score"]["beta"])
    n = d["score"]["time"]
    g = vector(d["score"]["values"])
    def value(p,K):
        return (1-beta)*beta**n*sum((a*b for a,b in zip(evolve(p,K,n),g)),F(0))
    return [(value(vector(p),K0),value(vector(p),KJ)) for p in d["initial_"+side]]

def effects(vs):
    return [abs(a-b) for a,b in vs]

class InitialMismatchArithmetic(unittest.TestCase):
    def setUp(self):
        self.d=load()
        self.exp=self.d["expected"]

    def test_fixed_subject_and_all_states(self):
        d=self.d
        self.assertEqual(d["states"],["false","true"])
        self.assertEqual(d["members"],["ordinary","adverse"])
        self.assertEqual(d["rows"]["baseline"],[["1","0"],["0","1"]])
        self.assertEqual(d["rows"]["intervention"],[["0","1"],["1","0"]])
        self.assertEqual(d["initial_fine"],[["1","0"],["1/2","1/2"]])
        self.assertEqual(d["initial_coarse"],[["9/10","1/10"],["3/5","2/5"]])
        self.assertEqual(d["initial_common"],[["9/10","0"],["1/2","2/5"]])
        self.assertEqual(d["score"],{"time":1,"values":["0","1"],"beta":"1/2"})
        for rows in d["rows"].values():
            for row in rows:
                self.assertEqual(sum(vector(row)),1)
                self.assertTrue(all(x>=0 for x in vector(row)))

    def test_common_mass_and_genuine_time_zero_tv(self):
        for p,q,x in zip(self.d["initial_fine"],self.d["initial_coarse"],self.d["initial_common"]):
            p,q,x=map(vector,(p,q,x))
            self.assertEqual(sum(p),1)
            self.assertEqual(sum(q),1)
            self.assertTrue(common_ok(x,p,q))
            self.assertEqual(sum(x),F(self.exp["common_mass"]))
            self.assertEqual(tv(p,q),F(self.exp["initial_tv"]))
            self.assertNotEqual(p,q)

    def test_actual_reference_rows_and_both_arm_errors(self):
        vf,vc=values(self.d,"fine"),values(self.d,"coarse")
        self.assertEqual(vf,[vector(x) for x in self.exp["fine_values"]])
        self.assertEqual(vc,[vector(x) for x in self.exp["coarse_values"]])
        for a,b in zip(vf,vc):
            for x,y in zip(a,b):
                self.assertEqual(abs(x-y),F(self.exp["each_arm_error"]))

    def test_full_domain_and_adverse_member(self):
        f,c=effects(values(self.d,"fine")),effects(values(self.d,"coarse"))
        self.assertEqual(min(f),F(self.exp["fine_margin"]))
        self.assertEqual(min(c),F(self.exp["coarse_margin"]))
        self.assertNotEqual(f[0],min(f))
        self.assertNotEqual(c[0],min(c))
        e=F(self.exp["each_arm_error"])
        self.assertEqual(abs(min(f)-min(c)),2*e)
        self.assertGreater(abs(min(f)-min(c)),0+e)
        self.assertGreater(abs(min(f)-min(c)),e+0)

    def test_constant_budget_reference_and_normalization(self):
        r=self.d["reference"]
        e,h,b=map(F,(r["epsilon"],r["eta"],r["beta"]))
        v=budget(e,h,b)
        self.assertEqual(v,F(self.exp["discounted_reference"]))
        self.assertNotEqual(v,v/(1-b))
        n=200
        partial=sum(((1-b)*b**j*(1-retained(e,[h]*j)) for j in range(n)),F(0))
        self.assertLessEqual(partial,v)
        self.assertLessEqual(v-partial,b**n)

    def test_variable_chronology(self):
        e=F(self.d["reference"]["epsilon"])
        hs=vector(self.d["variable_eta"])
        self.assertEqual(retained(e,hs),F(self.exp["variable_retained"]))
        self.assertEqual(1-retained(e,hs),F(self.exp["variable_defect"]))
        self.assertNotEqual(retained(e,hs),retained(e,[hs[-1]]*2))

    def test_zero_and_full_initial_edges(self):
        e=F(1,10)
        for b in (F(0),F(1,2),F(9,10)):
            self.assertEqual(budget(e,0,b),e)
            self.assertEqual(budget(1,F(1,5),b),1)
            self.assertEqual(budget(0,F(1,5),b),b*F(1,5)/(1-b*(1-F(1,5))))
        self.assertEqual(budget(e,F(1,5),0),e)
        with self.assertRaises(ValueError):
            budget(e,F(1,5),1)

    def test_malformed_initial_domination_and_mixed_point(self):
        p,q=vector(self.d["initial_fine"][0]),vector(self.d["initial_coarse"][0])
        self.assertFalse(common_ok((F(0),F(1)),p,q))
        self.assertFalse(common_ok((F(1),F(0)),q,p))
        self.assertNotEqual(q,(F(1),F(0)))
        self.assertNotEqual(q,(F(0),F(1)))

    def test_nonidentity_projection_and_separate_rows(self):
        d=self.d["nonidentity"]
        e,b=F(d["epsilon"]),F(d["beta"])
        for fine,coarse in zip(d["fine_rates"],d["coarse_rates"]):
            q=F(coarse)
            for rate in fine:
                p=F(rate)
                x=min(p,q)+min(1-p,1-q)
                self.assertEqual(x,F(19,20))
        self.assertEqual(budget(e,F(1,20),b),F(self.exp["nonidentity_budget"]))
        self.assertEqual(budget(0,F(1,20),b),F(self.exp["nonidentity_point_budget"]))

    def test_exact_additive_root(self):
        # Preserve the exact historical M-06 delta, then check every later
        # root addition against actual tracked Lean paths.
        from test_a04_actual_four_process import check_exact_additive_root, check_research_root

        merged = "6c6059c0e19ca77779f1c2082f5b424ffa3ab7d3"
        def git(*args):
            return subprocess.check_output(
                ["git","--no-replace-objects","-C",str(ROOT),*args],timeout=60)
        def paths(rev):
            raw=git("ls-tree","-r","-z","--name-only",rev,"--","PermanssonResearch/")
            return {p.decode("utf-8","strict") for p in raw.split(b"\0") if p.endswith(b".lean")}

        git("merge-base","--is-ancestor",BASELINE,merged)
        git("merge-base","--is-ancestor",merged,"HEAD")
        self.assertEqual(git("rev-parse",merged+":PermanssonResearch.lean").strip(),
                         b"cf8b2d46f19e409d5b422e8ed77925147fc58a86")
        original=git("show",BASELINE+":PermanssonResearch.lean")
        historical=git("show",merged+":PermanssonResearch.lean")
        m06_imports={("import "+module+"\n").encode() for module in MODULES}
        self.assertEqual(check_exact_additive_root(historical,original,m06_imports),4)
        prior,current=paths(merged),paths("HEAD")
        self.assertTrue(prior <= current)
        source=(ROOT/"PermanssonResearch.lean").read_bytes()
        self.assertEqual(source,git("show","HEAD:PermanssonResearch.lean"))
        added={("import "+p.removesuffix(".lean").replace("/",".")+"\n").encode()
               for p in current-prior}
        if added:
            self.assertEqual(check_exact_additive_root(source,historical,added),len(added))
        else:
            self.assertEqual(source,historical)
        self.assertEqual(check_research_root(source.decode("utf-8"),
            {p.removesuffix(".lean").replace("/",".") for p in current}),len(current))


if __name__=="__main__":
    unittest.main()
