"""Staged neutral composition positive, tamper, dependency and budget controls."""
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor/src"
for path in (ROOT,APP):
    if str(path) not in sys.path:
        sys.path.insert(0,str(path))

from verification.research.composition.contracts import WorkBudget, parse_request, digest, canonical_bytes
from verification.research.composition.executor import execute
from verification.research.composition.producer import propose
from verification.research.composition.verifier import verify
from permansson_app.errors import AppError

FIX = json.loads((Path(__file__).parent/"composition/fixtures.json").read_text(encoding="utf-8"))

def request():
    return deepcopy(FIX["three_node"])

def raw(obj):
    return canonical_bytes(obj)

class CompositionFoundationTests(unittest.TestCase):
    def assert_rejected(self,obj):
        with self.assertRaises(AppError):
            execute(raw(obj))

    def test_exact_three_node(self):
        candidate,checked = execute(raw(request()))
        self.assertEqual(checked["status"],"VERIFIED_EXACT_RATIONAL_CANDIDATE")
        self.assertEqual(checked["checked_nodes"],3)
        final = json.loads(candidate)["nodes"][-1]
        self.assertEqual(final["actual_distance"],"3")
        self.assertEqual(final["guarantee"]["bound"],"5")
        self.assertEqual(final["root_multiplicity"],{"ab":1,"bc":1})

    def test_not_clamped(self):
        data,_ = execute(raw(request()))
        self.assertGreater(Fraction(json.loads(data)["nodes"][-1]["guarantee"]["bound"]),1)

    def test_false_root(self):
        d=request(); d["nodes"][0]["bound"]="1"
        self.assert_rejected(d)

    def test_noncanonical_rational(self):
        d=request(); d["nodes"][0]["bound"]="4/2"
        self.assert_rejected(d)

    def test_unknown_registry(self):
        d=request(); d["registry"]="external"
        self.assert_rejected(d)

    def test_unknown_rule(self):
        d=request(); d["nodes"][2]["rule"]="external_entailment"
        self.assert_rejected(d)

    def test_self_or_forward_dependency(self):
        d=request(); d["nodes"][2]["parents"]=["ab","ac"]
        self.assert_rejected(d)
        d=request(); d["nodes"]=list(reversed(d["nodes"]))
        self.assert_rejected(d)

    def test_duplicate_edge(self):
        d=request(); d["nodes"][2]["parents"]=["ab","ab"]
        self.assert_rejected(d)

    def test_missing_dependency(self):
        d=request(); d["nodes"][2]["parents"]=["ab","missing"]
        self.assert_rejected(d)

    def test_wrong_intermediate(self):
        d=request(); d["nodes"][1]["subject"]["start"]["id"]="different"
        self.assert_rejected(d)

    def test_alias_value_change(self):
        d=request(); d["nodes"][1]["subject"]["start"]["value"]="1"
        self.assert_rejected(d)

    def test_wrong_metric_or_normalization(self):
        for k,v in (("metric","total_variation"),("normalization","clamped")):
            d=request(); d["nodes"][2]["subject"][k]=v
            self.assert_rejected(d)

    def test_external_premise_not_a_flag(self):
        d=request(); d["nodes"][2]["external_verified"]=True
        self.assert_rejected(d)

    def test_wrong_sum(self):
        d=request(); d["nodes"][2]["bound"]="4"
        self.assert_rejected(d)

    def test_dropped_node_invalidates_receipt(self):
        d=request(); candidate=propose(raw(d),WorkBudget())
        d["nodes"].pop()
        with self.assertRaises(AppError):
            verify(raw(d),candidate,WorkBudget())

    def test_rehashed_false_receipt(self):
        d=request(); candidate=json.loads(propose(raw(d),WorkBudget()))
        final=candidate["nodes"][-1]; final["guarantee"]["bound"]="1"
        final["receipt_sha256"]=digest({k:v for k,v in final.items() if k!="receipt_sha256"})
        with self.assertRaises(AppError):
            verify(raw(d),raw(candidate),WorkBudget())

    def test_tamper_source_provenance_and_proof_status(self):
        d=request(); candidate=json.loads(propose(raw(d),WorkBudget()))
        for key,value in (("lean_status","KERNEL_CHECKED"),("origin_authenticated",True),
                          ("scientific_claims_verified",True),("independent_acceptance",True)):
            c=deepcopy(candidate); c[key]=value
            with self.assertRaises(AppError):
                verify(raw(d),raw(c),WorkBudget())
        c=deepcopy(candidate); c["reference"]["commit"]="0"*40
        with self.assertRaises(AppError):
            verify(raw(d),raw(c),WorkBudget())
        c=deepcopy(candidate); c["nodes"][-1]["root_multiplicity"]["ab"]=2
        with self.assertRaises(AppError):
            verify(raw(d),raw(c),WorkBudget())

    def test_shared_budget_no_partial_pass(self):
        d=raw(request())
        with self.assertRaises(AppError):
            execute(d,work_limit=9)
        self.assertEqual(execute(d,work_limit=10)[1]["checked_nodes"],3)
        with self.assertRaises(AppError):
            WorkBudget(129)

    def test_duplicate_wire_key(self):
        with self.assertRaises(AppError):
            parse_request(b'{"format":"x","format":"y"}')

    def test_scope_and_no_numeric_promotion(self):
        _,checked=execute(raw(request()))
        self.assertEqual(checked["lean_status"],"NOT_EXECUTED")
        self.assertEqual(checked["empirical_identification"],"NOT_IDENTIFIED")
        self.assertIs(checked["origin_authenticated"],False)
        self.assertIs(checked["scientific_claims_verified"],False)

if __name__=="__main__":
    unittest.main()
