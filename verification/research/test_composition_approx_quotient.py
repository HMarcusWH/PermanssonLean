"""R4c2: actual R3 receipt, explicit typed coarse inputs, separate defects."""
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import ast
import json
import sys
import unittest

ROOT=Path(__file__).resolve().parents[2]
APP=ROOT/"apps/permansson/application-successor/src"
for p in (ROOT,APP):
    if str(p) not in sys.path:
        sys.path.insert(0,str(p))

from permansson_app.errors import AppError
from permansson_app.identity import canonical_bytes
from verification.research.composition.approx_quotient_contracts import REQUEST,REGISTRY,SCOPE,parse_request
from verification.research.composition.approx_quotient_executor import execute_approximate_quotient
from verification.research.composition.approx_quotient_verifier import verify_approximate_quotient
from verification.research.composition.quotient_contracts import QuotientWorkBudget
from verification.research.composition.quotient_executor import execute_exact_quotient

FIX=ROOT/"verification/research/composition"

def fixture(exact=False, name="nontrivial"):
    old=json.loads((FIX/"quotient_fixtures.json").read_bytes())[name]
    coarse=json.loads((FIX/"coarse_cq1_fixtures.json").read_bytes())[name]
    request={"format":REQUEST,"registry":REGISTRY,"scope":SCOPE,
             "upstream_request":old["upstream_request"],
             "quotient":old["quotient"],"coarse_models":coarse}
    if exact:
        return request
    source=request["upstream_request"]["upstream_request"]["transport"]
    def change(m,s,x,a,b):
        row=next(r for r in m["alpha"] if (r["s"],r["x"])==(s,x))
        row["weights"]={"a0":a,"a1":b}
    # Fine rows in one fiber differ; both original and approximate typed
    # sources remain admissible. Coarse inputs are explicitly supplied.
    change(source["cq1"]["baseline"],"u1","x0","19/20","1/20")
    change(source["approximate"]["baseline"],"u1","x0","17/20","3/20")
    for role,a,b in (("k0","19/20","1/20"),("k1","1/10","9/10"),
                     ("a0","17/20","3/20"),("a1","1/5","4/5")):
        change(coarse[role],"c0","x0",a,b)
    return request

def candidate(exact=False):
    raw=canonical_bytes(fixture(exact))
    wire,checked=execute_approximate_quotient(raw)
    return raw,json.loads(wire),checked

class ApproxQuotientCompositionTests(unittest.TestCase):
    def reject(self,raw,receipt):
        with self.assertRaises(AppError):
            verify_approximate_quotient(raw,canonical_bytes(receipt),QuotientWorkBudget())

    def test_nonlumpable_composition(self):
        raw,r,c=candidate()
        self.assertEqual(c["checked_nodes"],14)
        self.assertEqual(c["lean_status"],"NOT_EXECUTED")
        self.assertFalse(c["origin_authenticated"])
        self.assertEqual([n["property"]["defect"] for n in r["nodes"][:4]],
                         ["1/20","1/10","1/20","1/5"])
        m=r["nodes"][4]["result"]
        self.assertEqual(m["original"]["fine_margin"],"361/400")
        self.assertEqual(m["original"]["coarse_margin"],"357/400")
        self.assertEqual(m["approximate"]["fine_margin"],"289/400")
        self.assertEqual(m["approximate"]["coarse_margin"],"273/400")
        self.assertEqual(m["coarse_cq1_status"],"NOT_EVALUATED")
        # This is not exact lumpability even though R3 is valid.
        obj=json.loads(raw)
        from verification.research.composition.quotient_contracts import wrap_request
        with self.assertRaises(AppError):
            execute_exact_quotient(wrap_request(obj["upstream_request"],obj["quotient"]))

    def test_zero_defect(self):
        _,r,_=candidate(True)
        self.assertEqual([n["property"]["defect"] for n in r["nodes"][:4]],["0"]*4)
        m=r["nodes"][4]["result"]
        for role in ("original","approximate"):
            self.assertEqual(m[role]["fine_margin"],m[role]["coarse_margin"])

    def test_understated_defect(self):
        raw,r,_=candidate()
        r["nodes"][1]["property"]["defect"]="0"
        self.reject(raw,r)

    def test_swapped_roles(self):
        raw,r,_=candidate()
        r["nodes"][0],r["nodes"][1]=r["nodes"][1],r["nodes"][0]
        self.reject(raw,r)

    def test_wrong_margin(self):
        raw,r,_=candidate()
        r["nodes"][4]["result"]["approximate"]["coarse_margin"]="1"
        self.reject(raw,r)

    def test_changed_comparison_image(self):
        raw,r,_=candidate()
        r["nodes"][4]["comparison_image"]=[0]
        self.reject(raw,r)

    def test_changed_upstream(self):
        raw,r,_=candidate()
        r["upstream_receipt"]["nodes"][0]["result"]["property_error_budget"]="0"
        self.reject(raw,r)

    def test_wrong_source(self):
        raw,r,_=candidate()
        r["nodes"][1]["coarse_provider_receipt"]=r["nodes"][0]["coarse_provider_receipt"]
        self.reject(raw,r)

    def test_collapsed_selected_scope(self):
        with self.assertRaises(AppError):
            parse_request(canonical_bytes(fixture(True,"collapsed")))

    def test_shared_budget(self):
        with self.assertRaises(AppError):
            execute_approximate_quotient(canonical_bytes(fixture()),work_limit=1)

    def test_verifier_independent(self):
        source=FIX/"approx_quotient_verifier.py"
        tree=ast.parse(source.read_text())
        self.assertFalse(any("producer" in (n.module or "") for n in ast.walk(tree)
                             if isinstance(n,ast.ImportFrom)))


    def test_changed_inactive_physical_row(self):
        obj=fixture()
        m=obj["coarse_models"]["k1"]
        # At x1, action a0 has zero mass. Alter its physical row only.
        row=next(r for r in m["P"] if r["s"]=="c0" and r["x"]=="x1" and r["a"]=="a0")
        row["weights"]={"x0":"0","x1":"1/4","x2":"3/4"}
        from permansson_app.finite_world import induced_kernel, parse_finite_world
        self.assertEqual(induced_kernel(parse_finite_world(m)),
                         induced_kernel(parse_finite_world(fixture()["coarse_models"]["k1"])))
        with self.assertRaises(AppError):
            parse_request(canonical_bytes(obj))

    def test_fixed_source_candidate_metadata(self):
        from hashlib import sha256
        from verification.research.composition.approx_quotient_emit import emit_approximate_quotient_source
        raw,r,_=candidate()
        wire=canonical_bytes(r)
        source,meta=emit_approximate_quotient_source(raw,wire)
        self.assertEqual(meta["source_sha256"],sha256(source.encode("utf-8")).hexdigest())
        self.assertEqual(meta["lean_status"],"NOT_EXECUTED")
        self.assertEqual(len(meta["theorem_qualified_names"]),14)
        self.assertIn("literal_role_defects",source)
        self.assertIn("literal_coarse_approximate",source)
        self.assertIn("literal_actual_approximate_margin",source)
        self.assertFalse(meta["origin_authenticated"])

if __name__=="__main__":
    unittest.main()
