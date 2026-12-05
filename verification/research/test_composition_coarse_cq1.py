"""R4b: explicit coarse typed sources and paired realized-model certificate checks."""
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
from permansson_app.finite_world import parse_finite_world, induced_kernel
from permansson_app.identity import canonical_bytes
from verification.research.composition.contracts import digest
from verification.research.composition.quotient_contracts import QuotientWorkBudget
from verification.research.composition.coarse_cq1_contracts import (
    REQUEST,REGISTRY,SCOPE,parse_request,wire_registry)
from verification.research.composition.coarse_cq1_executor import execute_coarse_cq1
from verification.research.composition.coarse_cq1_verifier import verify_coarse_cq1

FIX=ROOT/"verification/research/composition/coarse_cq1_fixtures.json"
UP=ROOT/"verification/research/composition/quotient_fixtures.json"

def fixture(name="nontrivial"):
    return {"format":REQUEST,"registry":REGISTRY,"scope":SCOPE,
            "upstream_request":json.loads(UP.read_bytes())[name],
            "coarse_models":json.loads(FIX.read_bytes())[name]}

def make_request(name="nontrivial"):
    return canonical_bytes(fixture(name))

def candidate():
    raw=make_request()
    wire,checked=execute_coarse_cq1(raw)
    return raw,json.loads(wire),checked

def rehash(node):
    node["receipt_sha256"]=digest({k:v for k,v in node.items() if k!="receipt_sha256"})

class CoarseCQ1Tests(unittest.TestCase):
    def reject(self,raw,receipt):
        with self.assertRaises(AppError):
            verify_coarse_cq1(raw,canonical_bytes(receipt),QuotientWorkBudget())

    def test_exact_paired_certificates(self):
        _,r,c=candidate()
        self.assertEqual(c["checked_nodes"],20)
        self.assertEqual(c["shared_work_units"],600)
        self.assertEqual(c["status"],"VERIFIED_EXACT_RATIONAL_CANDIDATE")
        self.assertEqual(c["lean_status"],"NOT_EXECUTED")
        self.assertFalse(c["origin_authenticated"])
        self.assertFalse(c["independent_acceptance"])
        original,approx=r["nodes"][4:]
        self.assertEqual(original["finite_margin"],"15/16")
        self.assertEqual(approx["finite_margin"],"1269/1600")
        for node in (original,approx):
            self.assertEqual(node["fine_receipt"]["uniform_margin"],node["coarse_receipt"]["uniform_margin"])
            self.assertEqual(node["coarse_comparison_witnesses"],[["c0","x0"],["c0","x1"]])
            for receipt in (node["fine_receipt"],node["coarse_receipt"]):
                self.assertEqual(receipt["certificate_status"],"FINITE_CONSTITUTIVE_CERTIFICATE")
                self.assertEqual(receipt["min_region_survival"],"1")
                self.assertFalse(receipt["exact_GR_or_PR_certified"])
                self.assertEqual(receipt["lean_status"],"NOT_EXECUTED")

    def test_inherited_eta_and_lower_bound(self):
        _,r,_=candidate()
        self.assertEqual(r["nodes"][4]["coarse_receipt"]["eta"],"0")
        a=r["nodes"][5]
        self.assertEqual(a["coarse_receipt"]["eta"],"19/100")
        self.assertEqual(a["fine_receipt"]["eta"],"19/100")
        lower=r["upstream_receipt"]["nodes"][4]["result"]["retained_lower_bound"]
        self.assertEqual(lower,"299/400")
        self.assertGreater(Fraction(a["finite_margin"]),Fraction(lower))

    def test_all_four_coarse_sources(self):
        raw,r,_=candidate()
        _,_,c=parse_request(raw)
        for node,parent,role in zip(r["nodes"][:4],r["upstream_receipt"]["nodes"][:4],("k0","k1","a0","a1")):
            self.assertEqual(node["source_identity"],c.model(role).semantic_id())
            self.assertEqual(node["provider_receipt"]["kernel"],parent["result"]["coarse_kernel"])

    def test_singleton_comparison_rejected(self):
        with self.assertRaisesRegex(AppError,"two distinct comparison"):
            execute_coarse_cq1(make_request("collapsed"))

    def test_inactive_world_row_changed_same_kernel(self):
        obj=fixture()
        t=obj["coarse_models"]["k1"]
        before=induced_kernel(parse_finite_world(t))
        row=next(r for r in t["P"] if r["x"]=="x0" and r["a"]=="a0")
        row["weights"]={"x0":"0","x1":"0","x2":"1"}
        self.assertEqual(induced_kernel(parse_finite_world(t)),before)
        with self.assertRaises(AppError):
            parse_request(canonical_bytes(obj))

    def test_valid_typed_but_wrong_induced_model(self):
        obj=fixture()
        # Use a genuine mixed treatment for the actual matrix-binding control.
        obj["coarse_models"]["k1"]=deepcopy(obj["coarse_models"]["a0"])
        raw=canonical_bytes(obj)
        parse_request(raw)
        with self.assertRaisesRegex(AppError,"does not induce"):
            execute_coarse_cq1(raw)

    def test_partial_ordered_comparison_image(self):
        obj=fixture()
        q=obj["upstream_request"]["upstream_request"]["upstream_request"]["transport"]["cq1"]
        q["comparison"]=[["u1","x1"],["u0","x0"]]
        wire,_=execute_coarse_cq1(canonical_bytes(obj))
        r=json.loads(wire)
        self.assertEqual(r["nodes"][4]["coarse_receipt"]["comparison"],[["c0","x1"],["c0","x0"]])
        self.assertEqual(r["nodes"][4]["coarse_comparison_witnesses"],[["c0","x1"],["c0","x0"]])
        self.assertEqual(r["nodes"][4]["fine_comparison_witnesses"],q["comparison"])

    def test_foreign_coarse_coordinates(self):
        obj=fixture()
        obj["coarse_models"]["k0"]["states"]["world"].reverse()
        with self.assertRaises(AppError):
            parse_request(canonical_bytes(obj))

    def test_wrong_role_kernel_rehashed(self):
        raw,r,_=candidate()
        n=r["nodes"][1]
        n["provider_receipt"]=deepcopy(r["nodes"][0]["provider_receipt"])
        rehash(n)
        self.reject(raw,r)

    def test_wrong_parent_rehashed(self):
        raw,r,_=candidate()
        n=r["nodes"][4]
        n["parent_receipts"][0]=r["nodes"][1]["receipt_sha256"]
        rehash(n)
        self.reject(raw,r)

    def test_pair_swap(self):
        raw,r,_=candidate()
        r["nodes"][4:]=reversed(r["nodes"][4:])
        self.reject(raw,r)

    def test_wrong_label_rehashed(self):
        raw,r,_=candidate()
        n=r["nodes"][4]
        n["target"]="U"
        rehash(n)
        self.reject(raw,r)

    def test_duplicate_witness_rehashed(self):
        raw,r,_=candidate()
        n=r["nodes"][4]
        n["coarse_comparison_witnesses"][1]=n["coarse_comparison_witnesses"][0]
        rehash(n)
        self.reject(raw,r)

    def test_dropped_minimum_rehashed(self):
        raw,r,_=candidate()
        n=r["nodes"][4]
        n["coarse_receipt"]["comparison"].pop()
        n["coarse_receipt"]["comparison_effects"].pop()
        n["coarse_receipt"]["uniform_margin"]="1"
        n["finite_margin"]="1"
        rehash(n)
        self.reject(raw,r)

    def test_lower_bound_as_attained_margin(self):
        raw,r,_=candidate()
        n=r["nodes"][5]
        n["fine_receipt"]["uniform_margin"]="299/400"
        n["coarse_receipt"]["uniform_margin"]="299/400"
        n["finite_margin"]="299/400"
        rehash(n)
        self.reject(raw,r)

    def test_wrong_eta(self):
        raw,r,_=candidate()
        n=r["nodes"][5]
        n["coarse_receipt"]["eta"]="0"
        rehash(n)
        self.reject(raw,r)

    def test_region_property_substitution(self):
        raw,r,_=candidate()
        n=r["nodes"][4]
        n["coarse_receipt"]["property_set"]=deepcopy(n["coarse_receipt"]["region"])
        rehash(n)
        self.reject(raw,r)

    def test_wrong_region_survival(self):
        raw,r,_=candidate()
        n=r["nodes"][5]
        n["coarse_receipt"]["region_survival"].pop()
        rehash(n)
        self.reject(raw,r)

    def test_wrong_fine_approximate_receipt(self):
        raw,r,_=candidate()
        n=r["nodes"][5]
        n["fine_receipt"]=deepcopy(r["nodes"][4]["fine_receipt"])
        rehash(n)
        self.reject(raw,r)

    def test_unauthorized_status(self):
        raw,r,_=candidate()
        r["lean_status"]="PASS"
        r["origin_authenticated"]=True
        self.reject(raw,r)

    def test_shared_budget(self):
        raw=make_request()
        with self.assertRaises(AppError):
            execute_coarse_cq1(raw,work_limit=599)
        self.assertEqual(execute_coarse_cq1(raw,work_limit=600)[1]["shared_work_units"],600)

    def test_registry_inactive(self):
        reg=json.loads((ROOT/"research/post_v201/composition/coarse_cq1_rules.v1.json").read_bytes())
        self.assertEqual(reg,wire_registry())
        self.assertFalse(reg["active"])
        self.assertEqual(len(reg["graph"]),6)

    def test_consumer_imports(self):
        source=ROOT/"verification/research/composition/coarse_cq1_verifier.py"
        for node in ast.walk(ast.parse(source.read_text(encoding="utf-8"))):
            if isinstance(node,ast.ImportFrom):
                self.assertNotIn("producer",node.module or "")
                self.assertNotIn("executor",node.module or "")
                self.assertNotIn("engines",node.module or "")
            elif isinstance(node,ast.Import):
                for name in node.names:
                    self.assertNotIn("producer",name.name)
                    self.assertNotIn("executor",name.name)

if __name__=="__main__":
    unittest.main()
