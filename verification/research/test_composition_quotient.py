"""R4a neutral exact quotient, complete-domain and tamper regressions."""
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import product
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
from verification.research.composition.contracts import WorkBudget, digest
from verification.research.composition.property_budget_executor import execute_property_budget
from verification.research.composition.quotient_contracts import (
    parse_request, wire_registry, QuotientWorkBudget, ROLES, MAX_WORK_R4)
from verification.research.composition.quotient_executor import execute_exact_quotient
from verification.research.composition.quotient_verifier import verify_exact_quotient
from verification.research.composition.quotient_emit import emit_exact_quotient_source

FIX=ROOT/"verification/research/composition/quotient_fixtures.json"

def fixture(name="collapsed"):
    return json.loads(FIX.read_bytes())[name]

def expected(name):
    return json.loads(FIX.read_bytes())["expected"][name]

def make_request(name="collapsed"):
    return canonical_bytes(fixture(name))

def candidate(name="collapsed"):
    raw=make_request(name)
    wire,checked=execute_exact_quotient(raw)
    return raw,json.loads(wire),checked

def rehash(node):
    node["receipt_sha256"]=digest({k:v for k,v in node.items() if k!="receipt_sha256"})

def source_request(obj):
    return obj["upstream_request"]["upstream_request"]["transport"]

def path_enumeration(K, allowed, start, horizon):
    """Independent literal path sum, not a call to the recurrence producer."""
    if start not in allowed:
        return Fraction(0)
    total=Fraction(0)
    for tail in product(range(len(K)),repeat=horizon):
        path=(start,)+tail
        if not all(i in allowed for i in path):
            continue
        mass=Fraction(1)
        for i,j in zip(path,path[1:]):
            mass*=K[i][j]
        total+=mass
    return total

class ExactQuotientTests(unittest.TestCase):
    def reject(self,raw,receipt):
        with self.assertRaises(AppError):
            verify_exact_quotient(raw,canonical_bytes(receipt),QuotientWorkBudget())

    def test_collapsed(self):
        _,r,c=candidate()
        self.assertEqual(c["checked_nodes"],14)
        self.assertEqual(c["status"],"VERIFIED_EXACT_RATIONAL_CANDIDATE")
        self.assertFalse(c["origin_authenticated"])
        self.assertEqual(c["lean_status"],"NOT_EXECUTED")
        self.assertEqual(r["geometry"]["comparison_image"],[0])
        self.assertTrue(r["geometry"]["comparison_collapsed"])
        self.assertEqual(r["nodes"][4]["result"]["coarse_cq1_status"],"NOT_EVALUATED")
        self.assertEqual(r["nodes"][4]["result"]["original"]["finite_margin"],"1")
        self.assertEqual(r["nodes"][4]["result"]["approximate"]["finite_margin"],"9/10")
        self.assertEqual(c["shared_work_units"],250)

    def test_nontrivial(self):
        _,r,c=candidate("nontrivial")
        v=r["nodes"][4]["result"]
        self.assertEqual(r["geometry"]["comparison_image"],[0,1])
        self.assertEqual(v["original"]["coarse_effects"],["1","15/16"])
        self.assertEqual(v["approximate"]["coarse_effects"],["81/100","1269/1600"])
        self.assertEqual(v["original"]["finite_margin"],"15/16")
        self.assertEqual(v["approximate"]["finite_margin"],"1269/1600")
        self.assertEqual(v["retained_lower_bound"],"299/400")
        self.assertEqual(v["baseline_property_budget"],"19/100")
        self.assertEqual(v["intervention_property_budget"],"0")
        self.assertEqual(v["coarse_cq1_status"],"NOT_EVALUATED")
        self.assertEqual(c["shared_work_units"],432)

    def test_all_literal_tables(self):
        for name in ("collapsed","nontrivial"):
            _,r,_=candidate(name)
            e=expected(name)
            self.assertEqual([x["result"]["coarse_kernel"] for x in r["nodes"][:4]],e["coarse_kernels"])
            self.assertEqual([x["result"]["coarse_property_table"] for x in r["nodes"][:4]],
                             e["coarse_property_tables"])
            self.assertEqual(r["nodes"][4]["result"]["original"]["fine_effects"],e["original_effects"])
            self.assertEqual(r["nodes"][4]["result"]["approximate"]["fine_effects"],e["approximate_effects"])

    def test_independent_path_enumeration(self):
        for name in ("collapsed","nontrivial"):
            raw,r,_=candidate(name)
            _,_,q=parse_request(raw)
            fine={n["id"]:n for n in r["upstream_receipt"]["upstream_receipt"]["nodes"]}
            allowed={q.upstream.states.index(y) for y in q.upstream.property_set}
            for spec,node in zip(ROLES,r["nodes"][:4]):
                K=[[Fraction(v) for v in row] for row in fine[spec[0]]["provider_receipt"]["kernel"]]
                C=[[Fraction(v) for v in row] for row in node["result"]["coarse_kernel"]]
                for t in range(q.upstream.horizon+1):
                    for i,c in enumerate(q.projection):
                        f=path_enumeration(K,allowed,i,t)
                        g=path_enumeration(C,set(q.coarse_property),c,t)
                        self.assertEqual(f,g)
                        self.assertEqual(f,Fraction(node["result"]["fine_property_table"][t][i]))
                        self.assertEqual(g,Fraction(node["result"]["coarse_property_table"][t][c]))

    def test_ordered_partial_fiber_comparison(self):
        obj=fixture("nontrivial")
        source_request(obj)["cq1"]["comparison"]=[["u1","x1"],["u0","x0"]]
        raw=canonical_bytes(obj)
        wire,_=execute_exact_quotient(raw)
        r=json.loads(wire)
        self.assertEqual(r["geometry"]["comparison_fine"],[["u1","x1"],["u0","x0"]])
        self.assertEqual(r["geometry"]["comparison_image"],[1,0])
        self.assertEqual(r["nodes"][4]["result"]["original"]["coarse_effects"],["15/16","1"])
        self.assertEqual(r["pair_receipts"][0]["receipt"]["comparison_fine_indices"],list(range(6)))

    def test_distinct_pairs_not_cross_interventions(self):
        raw,r,_=candidate("nontrivial")
        _,_,q=parse_request(raw)
        for p,(pair,a,b) in zip(r["pair_receipts"],(("original","k0","k1"),("approximate","a0","a1"))):
            self.assertEqual(p["id"],pair)
            self.assertEqual([m["source_identity"] for m in p["receipt"]["profiles"]],
                             [q.upstream.model(a).semantic_id(),q.upstream.model(b).semantic_id()])
        self.assertNotEqual(r["pair_receipts"][0]["receipt"]["baseline_identity"],
                            r["pair_receipts"][1]["receipt"]["baseline_identity"])

    def test_treatment_only_nonlumpable(self):
        obj=fixture()
        t=source_request(obj)
        for model in (t["cq1"]["intervention"]["treated"],t["approximate"]["treated"]):
            row=next(x for x in model["alpha"] if (x["s"],x["x"])==("u1","x0"))
            row["weights"]={"a0":"1/2","a1":"1/2"}
        # Upstream positive finite certificate still exists; quotient rejects
        # only because the intervention fails complete lumpability.
        execute_property_budget(canonical_bytes(obj["upstream_request"]))
        with self.assertRaises(AppError):
            execute_exact_quotient(canonical_bytes(obj))

    def test_property_not_fiber_saturated(self):
        obj=fixture()
        source_request(obj)["cq1"]["property_set"]=[["u0","x0"]]
        with self.assertRaises(AppError):
            parse_request(canonical_bytes(obj))

    def test_region_not_fiber_saturated(self):
        obj=fixture()
        source_request(obj)["cq1"]["region"].remove(["u1","x1"])
        with self.assertRaises(AppError):
            parse_request(canonical_bytes(obj))

    def test_non_type_respecting_map(self):
        obj=fixture()
        obj["quotient"]["joint_map"]={}
        with self.assertRaises(AppError):
            parse_request(canonical_bytes(obj))

    def test_non_surjective_map(self):
        obj=fixture()
        obj["quotient"]["world_map"]["x1"]="x0"
        with self.assertRaises(AppError):
            parse_request(canonical_bytes(obj))

    def test_wrong_stochastic_fiber_matrix(self):
        raw,r,_=candidate()
        n=r["nodes"][1]
        n["result"]["coarse_kernel"]=[["1","0"],["0","1"]]
        rehash(n)
        self.reject(raw,r)

    def test_wrong_pair_receipt_rehashed(self):
        raw,r,_=candidate()
        p=r["pair_receipts"][0]
        p["receipt"]["profiles"][1]["coarse_kernel"]=[["1","0"],["0","1"]]
        rehash(p)
        self.reject(raw,r)

    def test_pair_swap(self):
        raw,r,_=candidate()
        r["pair_receipts"].reverse()
        self.reject(raw,r)

    def test_role_swap(self):
        raw,r,_=candidate()
        r["nodes"][0],r["nodes"][1]=r["nodes"][1],r["nodes"][0]
        self.reject(raw,r)

    def test_rehashed_parent(self):
        raw,r,_=candidate()
        n=r["nodes"][0]
        n["parent_receipts"][0]=r["nodes"][1]["parent_receipts"][0]
        rehash(n)
        self.reject(raw,r)

    def test_foreign_literal_subject(self):
        raw,r,_=candidate()
        obj=json.loads(raw)
        source_request(obj)["cq1"]["comparison"].reverse()
        self.reject(canonical_bytes(obj),r)

    def test_dropped_minimum_comparison(self):
        raw,r,_=candidate("nontrivial")
        r["geometry"]["comparison_image"]=[0]
        n=r["nodes"][4]
        n["result"]["original"]["coarse_effects"]=["1"]
        n["result"]["original"]["finite_margin"]="1"
        rehash(n)
        self.reject(raw,r)

    def test_false_coarse_margin(self):
        raw,r,_=candidate("nontrivial")
        n=r["nodes"][4]
        n["result"]["approximate"]["finite_margin"]="299/400"
        rehash(n)
        self.reject(raw,r)

    def test_region_substituted_for_property(self):
        raw,r,_=candidate()
        n=r["nodes"][0]
        n["result"]["coarse_property_table"]=deepcopy(n["result"]["coarse_region_table"])
        rehash(n)
        self.reject(raw,r)

    def test_wrong_time_zero(self):
        raw,r,_=candidate()
        n=r["nodes"][2]
        n["result"]["coarse_property_table"][0][0]="9/10"
        rehash(n)
        self.reject(raw,r)

    def test_wrong_horizon(self):
        raw,r,_=candidate()
        r["nodes"][0]["horizon"]=0
        rehash(r["nodes"][0])
        self.reject(raw,r)

    def test_coarse_cq1_promotion(self):
        raw,r,_=candidate()
        n=r["nodes"][4]
        n["result"]["coarse_cq1_status"]="FINITE_CONSTITUTIVE_CERTIFICATE"
        rehash(n)
        self.reject(raw,r)

    def test_unauthorized_status(self):
        raw,r,_=candidate()
        r["lean_status"]="PASS"
        r["origin_authenticated"]=True
        self.reject(raw,r)

    def test_shared_counter(self):
        for name in ("collapsed","nontrivial"):
            raw=make_request(name)
            need=expected(name)["work"]
            with self.assertRaises(AppError):
                execute_exact_quotient(raw,work_limit=need-1)
            self.assertEqual(execute_exact_quotient(raw,work_limit=need)[1]["shared_work_units"],need)
        with self.assertRaises(AppError):
            WorkBudget(129)
        with self.assertRaises(AppError):
            QuotientWorkBudget(MAX_WORK_R4+1)

    def test_registry_inactive(self):
        registry=json.loads((ROOT/"research/post_v201/composition/quotient_rules.v1.json").read_bytes())
        self.assertEqual(registry,wire_registry())
        self.assertFalse(registry["active"])
        self.assertEqual(len(registry["graph"]),5)

    def test_consumer_imports(self):
        source=ROOT/"verification/research/composition/quotient_verifier.py"
        for node in ast.walk(ast.parse(source.read_text(encoding="utf-8"))):
            if isinstance(node,ast.ImportFrom):
                self.assertNotIn("producer",node.module or "")
                self.assertNotIn("executor",node.module or "")
                self.assertNotIn("engines",node.module or "")
            elif isinstance(node,ast.Import):
                for name in node.names:
                    self.assertNotIn("producer",name.name)
                    self.assertNotIn("executor",name.name)

    def test_literal_source_binding_and_dimension_cap(self):
        raw=make_request()
        wire,checked=execute_exact_quotient(raw)
        source,meta=emit_exact_quotient_source(raw,wire)
        self.assertEqual(meta["checked_receipt_sha256"],checked["receipt_sha256"])
        self.assertEqual(meta["source_sha256"],sha256(source.encode()).hexdigest())
        self.assertEqual(len(meta["theorem_qualified_names"]),18)
        self.assertEqual(meta["lean_status"],"NOT_EXECUTED")
        self.assertIn("theorem quotient_composed",source)
        raw6=make_request("nontrivial")
        wire6,_=execute_exact_quotient(raw6)
        with self.assertRaises(AppError):
            emit_exact_quotient_source(raw6,wire6)

if __name__=="__main__":
    unittest.main()
