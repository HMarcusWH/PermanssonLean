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
from verification.research.composition.contracts import digest
from verification.research.composition.quotient_contracts import QuotientWorkBudget
from test_composition_approx_quotient_role import literal_prefix_tv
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

def rehash(node):
    """Refresh untrusted candidate checksums after deliberate tampering."""
    node["receipt_sha256"]=digest({k:v for k,v in node.items() if k!="receipt_sha256"})

def rehash_role_and_aggregate(receipt,index):
    nodes=receipt["nodes"]
    rehash(nodes[index])
    nodes[4]["parent_receipts"]=[n["receipt_sha256"] for n in nodes[:4]]
    rehash(nodes[4])

class ApproxQuotientCompositionTests(unittest.TestCase):
    def reject(self,raw,receipt):
        with self.assertRaises(AppError):
            verify_approximate_quotient(raw,canonical_bytes(receipt),QuotientWorkBudget())

    def test_nonlumpable_composition(self):
        raw,r,c=candidate()
        self.assertEqual(c["checked_nodes"],14)
        self.assertEqual(c["shared_work_units"],720)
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
        self.assertEqual(r["nodes"][4]["comparison_image"],[0,1])
        self.assertEqual(m["original"]["quotient_budget"],"23/80")
        self.assertEqual(m["approximate"]["quotient_budget"],"183/400")
        self.assertEqual(m["original"]["coarse_lower_bound"],"123/200")
        self.assertEqual(m["approximate"]["coarse_lower_bound"],"53/200")
        self.assertEqual(m["inherited_fine_approximate_lower_bound"],"57/80")
        self.assertEqual(m["coarse_approximate_inherited_lower_bound"],"51/200")
        self.assertEqual(m["cross_role_budgets"],{
            "baseline":{"fine":"19/100","coarse":"77/200"},
            "intervention":{"fine":"0","coarse":"11/20"}})
        # Reconstruct the complete fine projected path laws from independently
        # checked matrix receipts. Test every fine start and every time.
        _,_,subject=parse_request(raw)
        q=subject.quotient
        parents={n["id"]:n for n in r["upstream_receipt"]["upstream_receipt"]["nodes"]}
        maxima=("39/400","1/10","7/80","1/5")
        for role,node,want in zip(("k0","k1","a0","a1"),r["nodes"][:4],maxima):
            self.assertEqual(node["role"],role)
            K=tuple(tuple(map(Fraction,row)) for row in parents[role]["provider_receipt"]["kernel"])
            C=tuple(tuple(map(Fraction,row)) for row in node["coarse_provider_receipt"]["kernel"])
            for t in range(q.upstream.horizon+1):
                distances=[literal_prefix_tv(K,C,i,t,q.projection) for i in range(len(K))]
                self.assertLessEqual(max(distances),Fraction(node["property"]["envelope"][t]))
                if t==q.upstream.horizon:
                    self.assertEqual(max(distances),Fraction(want))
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
        for key in ("property","region"):
            prop=r["nodes"][1][key]
            prop["defect"]="0"
            prop["row_tv"]=["0"]*len(prop["row_tv"])
            prop["envelope"]=["0"]*len(prop["envelope"])
        rehash_role_and_aggregate(r,1)
        self.reject(raw,r)

    def test_swapped_roles(self):
        raw,r,_=candidate()
        r["nodes"][0],r["nodes"][1]=r["nodes"][1],r["nodes"][0]
        self.reject(raw,r)

    def test_wrong_margin(self):
        raw,r,_=candidate()
        for value in ("1",r["nodes"][4]["result"]["coarse_approximate_inherited_lower_bound"]):
            mutated=deepcopy(r)
            mutated["nodes"][4]["result"]["approximate"]["coarse_margin"]=value
            rehash(mutated["nodes"][4])
            self.reject(raw,mutated)

    def test_changed_comparison_image(self):
        raw,r,_=candidate()
        r["nodes"][4]["comparison_image"]=[0]
        rehash(r["nodes"][4])
        self.reject(raw,r)

    def test_changed_upstream(self):
        raw,r,_=candidate()
        r["upstream_receipt"]["nodes"][0]["result"]["property_error_budget"]="0"
        self.reject(raw,r)

    def test_wrong_source(self):
        raw,r,_=candidate()
        r["nodes"][1]["coarse_provider_receipt"]=r["nodes"][0]["coarse_provider_receipt"]
        rehash_role_and_aggregate(r,1)
        self.reject(raw,r)

    def test_collapsed_selected_scope(self):
        with self.assertRaises(AppError):
            parse_request(canonical_bytes(fixture(True,"collapsed")))

    def test_shared_budget(self):
        raw=canonical_bytes(fixture())
        wire,checked=execute_approximate_quotient(raw,work_limit=720)
        self.assertEqual(checked["shared_work_units"],720)
        for limit in (1,719):
            with self.assertRaises(AppError):
                execute_approximate_quotient(raw,work_limit=limit)
        budget=QuotientWorkBudget(360)
        verified=verify_approximate_quotient(raw,wire,budget)
        self.assertEqual(verified["receipt_sha256"],checked["receipt_sha256"])
        self.assertEqual(budget.used,360)
        with self.assertRaises(AppError):
            verify_approximate_quotient(raw,wire,QuotientWorkBudget(359))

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
        raw,r,checked=candidate()
        wire=canonical_bytes(r)
        source,meta=emit_approximate_quotient_source(raw,wire)
        _,upraw,_=parse_request(raw)
        self.assertEqual(meta["source_sha256"],sha256(source.encode("utf-8")).hexdigest())
        self.assertEqual(meta["request_bytes_sha256"],sha256(raw).hexdigest())
        self.assertEqual(meta["receipt_bytes_sha256"],sha256(wire).hexdigest())
        self.assertEqual(meta["upstream_request_bytes_sha256"],sha256(upraw).hexdigest())
        self.assertEqual(meta["checked_receipt_sha256"],checked["receipt_sha256"])
        self.assertEqual(meta["scope"],"FIXED_NEUTRAL_2x3_TO_1x3_FOUR_ROLE_SOURCE")
        self.assertEqual(meta["lean_status"],"NOT_EXECUTED")
        self.assertIs(meta["independent_acceptance"],False)
        self.assertEqual(meta["empirical_identification"],"NOT_IDENTIFIED")
        self.assertEqual(len(meta["theorem_qualified_names"]),14)
        # All eight models still contribute their complete alpha/P/U equalities.
        # Only the proof construction changes: one kernel decision per clause.
        primitive=source.split("theorem literal_primitives :\n",1)[1].split(
            "\ntheorem literal_matrices :",1)[0]
        statement,proof=primitive.split(" := by\n",1)
        clauses=statement.split(" ∧\n  ")
        names=("fine0","fine1","fineA0","fineA1",
               "coarseK0","coarseK1","coarseKA0","coarseKA1")
        expected=[f"{name}.{field}" for name in names
                  for field in ("alpha","world","update")]
        self.assertEqual(len(clauses),24)
        for clause,field in zip(clauses,expected):
            self.assertIn(", "+field+" ",clause)
        self.assertEqual(proof.strip(),
                         "refine ⟨"+", ".join(["?_"]*24)+"⟩\n  all_goals decide +kernel")
        self.assertIn("literal_role_defects",source)
        self.assertIn("literal_coarse_approximate",source)
        self.assertIn("literal_actual_approximate_margin",source)
        self.assertFalse(meta["origin_authenticated"])

if __name__=="__main__":
    unittest.main()
