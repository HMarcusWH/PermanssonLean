"""R4c1: independently checked actual finite-law arithmetic fixtures."""
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import ast
import sys
import unittest

ROOT=Path(__file__).resolve().parents[2]
APP=ROOT/"apps/permansson/application-successor/src"
for p in (ROOT,APP):
    if str(p) not in sys.path:
        sys.path.insert(0,str(p))

from permansson_app.errors import AppError
from verification.research.composition.approx_quotient_role_producer import propose_role
from verification.research.composition.approx_quotient_role_verifier import check_role

# Neutral abstract state labels. Fine states 0 and 2 belong to one fiber but
# have different projected successor laws. The fine projection is not assumed
# Markov; the second fine row cannot be replaced by the first representative.
K=tuple(tuple(map(F,row)) for row in (("9/10","1/10","0","0"),("0","1","0","0"),("0","0","4/5","1/5"),("0","0","0","1")))
C=tuple(tuple(map(F,row)) for row in (("9/10","1/10"),("0","1")))
STATES=(("u0","x0"),("u0","x1"),("u1","x0"),("u1","x1"))
COARSE=(("c0","x0"),("c0","x1"))
PROJ=(0,1,0,1)
FIBERS=((0,2),(1,3))
SELECTED=(STATES[0],STATES[2])
COARSE_SELECTED=COARSE[:1]

def args(h=2):
    return K,C,STATES,COARSE,PROJ,FIBERS,SELECTED,COARSE_SELECTED,h

def literal_path_sum(M,start,allowed,h):
    total=F(0)
    for tail in product(range(len(M)),repeat=h):
        p=(start,)+tail
        if not all(i in allowed for i in p):
            continue
        mass=F(1)
        for i,j in zip(p,p[1:]):
            mass*=M[i][j]
        total+=mass
    return total

def literal_projected_path_law(M,start,h,projection):
    """Enumerate the complete point-started prefix law, not just survival."""
    masses={}
    for tail in product(range(len(M)),repeat=h):
        path=(start,)+tail
        mass=F(1)
        for i,j in zip(path,path[1:]):
            mass*=M[i][j]
        key=tuple(projection[i] for i in path)
        masses[key]=masses.get(key,F(0))+mass
    if sum(masses.values(),F(0))!=1:
        raise AssertionError("independently enumerated prefix law is not normalized")
    return masses

def literal_prefix_tv(K,C,start,h,projection):
    """Project actual fine histories before comparing complete prefix laws."""
    fine=literal_projected_path_law(K,start,h,projection)
    coarse=literal_projected_path_law(C,projection[start],h,tuple(range(len(C))))
    support=fine.keys() | coarse.keys()
    return sum((abs(fine.get(k,F(0))-coarse.get(k,F(0))) for k in support),F(0))/2

class ApproxQuotientRoleTests(unittest.TestCase):
    def test_nonlumpable(self):
        r=propose_role(*args())
        self.assertEqual(check_role(*args(),r),r)
        self.assertEqual(r["row_tv"],["0","0","1/10","0"])
        self.assertEqual(r["defect"],"1/10")
        self.assertEqual(r["envelope"],["0","1/10","19/100"])
        self.assertEqual(r["fine_table"][-1],["81/100","0","16/25","0"])
        self.assertEqual(r["coarse_table"][-1],["81/100","0"])
        self.assertEqual(r["errors"][-1],["0","0","17/100","0"])

    def test_path_sum(self):
        r=propose_role(*args(4))
        check_role(*args(4),r)
        for t in range(5):
            for i,c in enumerate(PROJ):
                self.assertEqual(F(r["fine_table"][t][i]),literal_path_sum(K,i,{0,2},t))
                self.assertEqual(F(r["coarse_table"][t][c]),literal_path_sum(C,c,{0},t))
                self.assertLessEqual(literal_prefix_tv(K,C,i,t,PROJ),F(r["envelope"][t]))
        self.assertEqual(literal_prefix_tv(K,C,2,2,PROJ),F("17/100"))

    def test_time_zero(self):
        r=propose_role(*args(0))
        check_role(*args(0),r)
        self.assertEqual(r["envelope"],["0"])
        self.assertEqual(r["errors"],[["0","0","0","0"]])

    def test_every_row_defect(self):
        r=propose_role(*args())
        r["defect"]="0"
        r["row_tv"]=["0","0","0","0"]
        r["envelope"]=["0","0","0"]
        with self.assertRaises(AppError):
            check_role(*args(),r)

    def test_tampered_result(self):
        r=propose_role(*args())
        for field in ("projected_rows","fine_table","coarse_table","errors","envelope"):
            bad=deepcopy(r)
            if field=="envelope":
                bad[field][-1]="1"
            else:
                bad[field][-1][0]="1"
            if bad!=r:
                with self.assertRaises(AppError):
                    check_role(*args(),bad)

    def test_dropped_fiber(self):
        receipt=propose_role(*args())
        a=list(args())
        a[5]=[list(f) for f in FIBERS]
        self.assertEqual(check_role(*a,receipt),receipt)
        invalid=(
            ((0,),(1,3)),
            ((False,2),(True,3)),
            ((F(0),F(2)),(F(1),F(3))),
            ((0.0,2.0),(1.0,3.0)),
            None,
            (0,(1,3)),
            ((),(1,3)),
            ((0,2),(1,4)),
            ((2,0),(1,3)),
        )
        for fibers in invalid:
            with self.subTest(fibers=fibers):
                a[5]=fibers
                with self.assertRaises(AppError):
                    check_role(*a,receipt)

    def test_non_descending_property(self):
        a=list(args())
        a[6]=STATES[:1]
        with self.assertRaises(AppError):
            check_role(*a,propose_role(*args()))

    def test_unnormalized_row(self):
        a=list(args())
        a[0]=(K[0],(F(0),F(1),F(1),F(0)),K[2],K[3])
        with self.assertRaises(AppError):
            check_role(*a,propose_role(*args()))

    def test_independent_checker(self):
        source=ROOT/"verification/research/composition/approx_quotient_role_verifier.py"
        tree=ast.parse(source.read_text())
        imported=[n.module or "" for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)]
        self.assertFalse(any("producer" in p for p in imported))

if __name__=="__main__":
    unittest.main()
