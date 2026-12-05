"""R3 numeric composition: neutral finite arithmetic, not domain inputs."""
from copy import deepcopy
from hashlib import sha256
import ast
import json
from pathlib import Path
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
from verification.research.composition.provider_registry import GRAPH
from verification.research.composition.provider_emit import emit_provider_source
from verification.research.composition.property_budget_contracts import wrap_request, parse_request, wire_registry
from verification.research.composition.property_budget_executor import execute_property_budget
from verification.research.composition.property_budget_verifier import verify_property_budget
from verification.research.composition.property_budget_emit import emit_property_budget_source

FIX=ROOT/"verification/research/composition/provider_fixtures.json"

def make_request():
    # Keep every original literal primitive except the approximate treated
    # model is now exactly the original treated model. Enlarge R to all
    # states while leaving Q and all comparison starts unchanged.
    d=deepcopy(json.loads(FIX.read_text(encoding="utf-8"))["reified_four_state"])
    q=d["transport"]["cq1"]
    states=q["baseline"]["states"]
    q["region"]=[[s,x] for s in states["strategic"] for x in states["world"]]
    d["transport"]["approximate"]["treated"]=deepcopy(q["intervention"]["treated"])
    return wrap_request(d)

def candidate(raw=None):
    if raw is None:
        raw=make_request()
    wire,checked=execute_property_budget(raw)
    return raw,json.loads(wire),checked

def rehash(node):
    node["receipt_sha256"]=digest({k:v for k,v in node.items() if k!="receipt_sha256"})

class PrefixPropertyBudgetTests(unittest.TestCase):
    def reject(self,raw,receipt):
        with self.assertRaises(AppError):
            verify_property_budget(raw,canonical_bytes(receipt),WorkBudget())

    def test_asymmetric_distinct_property(self):
        raw,receipt,checked=candidate()
        _,_,subject=parse_request(raw)
        self.assertNotEqual(subject.region,subject.property_set)
        self.assertEqual(checked["checked_nodes"],9)
        self.assertEqual(checked["status"],"VERIFIED_EXACT_RATIONAL_CANDIDATE")
        self.assertEqual(checked["lean_status"],"NOT_EXECUTED")
        self.assertFalse(checked["origin_authenticated"])
        b,j=receipt["nodes"]
        self.assertEqual((b["role"],j["role"]),("baseline","intervention"))
        self.assertEqual(b["result"]["row_tv_budget"],"1/10")
        self.assertEqual(b["result"]["property_error_budget"],"1/10")
        self.assertEqual(j["result"]["row_tv_budget"],"0")
        self.assertEqual(j["result"]["property_error_budget"],"0")
        self.assertEqual(b["result"]["original_table"],[["1","0","1","0"],["1","0","1","0"]])
        self.assertEqual(b["result"]["approximate_table"],[["1","0","1","0"],["9/10","0","9/10","0"]])
        self.assertEqual(j["result"]["original_table"],j["result"]["approximate_table"])
        self.assertEqual([x["abs_error"] for x in b["result"]["comparison_values"]],["1/10","1/10"])
        self.assertEqual([x["abs_error"] for x in j["result"]["comparison_values"]],["0","0"])
        self.assertEqual([x["state"] for x in b["result"]["comparison_values"]],[list(y) for y in subject.comparison])
        records={n["id"]:n for n in receipt["upstream_receipt"]["nodes"]}
        self.assertEqual(records["survival"]["provider_receipt"]["baseline_survival"][-1],["1"]*4)
        self.assertEqual(records["transport"]["provider_receipt"]["transported_margin"],"9/10")

    def test_registry_inactive_and_bound(self):
        registry=json.loads((ROOT/"research/post_v201/composition/property_budget_rules.v1.json").read_text(encoding="utf-8"))
        self.assertEqual(registry,wire_registry())
        self.assertFalse(registry["active"])
        self.assertEqual(registry["metric"],"EVENT_TV")
        self.assertEqual([x["parents"] for x in registry["graph"]],
                         [["k0","a0","transport"],["k1","a1","transport"]])

    def test_shared_counter(self):
        raw=make_request()
        _,_,subject=parse_request(raw)
        need=2*(sum(1+len(parents) for _,_,parents in GRAPH)
                +2*(4+len(subject.states)+len(subject.comparison)))
        self.assertEqual(need,74)
        with self.assertRaises(AppError):
            execute_property_budget(raw,work_limit=need-1)
        self.assertEqual(execute_property_budget(raw,work_limit=need)[1]["checked_nodes"],9)

    def test_swapped_roles(self):
        raw,r,_=candidate()
        r["nodes"].reverse()
        self.reject(raw,r)

    def test_wrong_parent_rehashed(self):
        raw,r,_=candidate()
        r["nodes"][0]["parent_receipts"][0]=r["nodes"][1]["parent_receipts"][0]
        rehash(r["nodes"][0])
        self.reject(raw,r)

    def test_wrong_property_rehashed(self):
        raw,r,_=candidate()
        _,_,subject=parse_request(raw)
        r["nodes"][0]["property_set"]=[list(y) for y in subject.region]
        rehash(r["nodes"][0])
        self.reject(raw,r)

    def test_region_table_is_not_property(self):
        raw,r,_=candidate()
        r["nodes"][0]["result"]["original_table"]=deepcopy(
            r["upstream_receipt"]["nodes"][4]["provider_receipt"]["baseline_survival"])
        rehash(r["nodes"][0])
        self.reject(raw,r)

    def test_wrong_horizon(self):
        raw,r,_=candidate()
        r["nodes"][0]["horizon"]=0
        rehash(r["nodes"][0])
        self.reject(raw,r)

    def test_wrong_time_zero(self):
        raw,r,_=candidate()
        r["nodes"][0]["result"]["approximate_table"][0][0]="9/10"
        rehash(r["nodes"][0])
        self.reject(raw,r)

    def test_drop_comparison(self):
        raw,r,_=candidate()
        r["nodes"][0]["comparison"].pop()
        r["nodes"][0]["result"]["comparison_values"].pop()
        rehash(r["nodes"][0])
        self.reject(raw,r)

    def test_wrong_property_error(self):
        raw,r,_=candidate()
        r["nodes"][0]["result"]["comparison_values"][0]["abs_error"]="0"
        rehash(r["nodes"][0])
        self.reject(raw,r)

    def test_swap_budgets(self):
        raw,r,_=candidate()
        for key in ("row_tv_budget","property_error_budget"):
            b,j=r["nodes"]
            b["result"][key],j["result"][key]=j["result"][key],b["result"][key]
        for n in r["nodes"]:
            rehash(n)
        self.reject(raw,r)

    def test_no_generic_metric_conversion(self):
        raw,r,_=candidate()
        r["nodes"][0]["metric"]="W1"
        rehash(r["nodes"][0])
        self.reject(raw,r)

    def test_status_promotion_rejected(self):
        raw,r,_=candidate()
        for key,value in (("lean_status","KERNEL_CHECKED"),("origin_authenticated",True),
                          ("scientific_claims_verified",True),("independent_acceptance",True)):
            bad=deepcopy(r)
            bad[key]=value
            self.reject(raw,bad)

    def test_upstream_tampering(self):
        raw,r,_=candidate()
        r["upstream_receipt"]["nodes"][-1]["provider_receipt"]["delta_baseline"]="0"
        rehash(r["upstream_receipt"]["nodes"][-1])
        self.reject(raw,r)

    def test_foreign_literal_subject(self):
        raw,r,_=candidate()
        obj=json.loads(raw)
        approx=obj["upstream_request"]["transport"]["approximate"]["baseline"]
        for row in approx["alpha"]:
            row["weights"]={"a0":"19/20","a1":"1/20"}
        foreign=canonical_bytes(obj)
        self.assertEqual(execute_property_budget(foreign)[1]["checked_nodes"],9)
        self.reject(foreign,r)

    def test_literal_source_binding(self):
        raw,r,checked=candidate()
        wire=canonical_bytes(r)
        source,meta=emit_property_budget_source(raw,wire)
        _,upraw,_=parse_request(raw)
        prior,prior_meta=emit_provider_source(upraw,canonical_bytes(r["upstream_receipt"]))
        self.assertTrue(source.startswith("import PermanssonResearch.Composition.PrefixPropertyBudget\n"+prior))
        self.assertEqual(meta["upstream_source_sha256"],prior_meta["source_sha256"])
        self.assertEqual(meta["source_sha256"],sha256(source.encode("utf-8")).hexdigest())
        self.assertEqual(meta["checked_receipt_sha256"],checked["receipt_sha256"])
        self.assertEqual(len(meta["theorem_qualified_names"]),14)
        self.assertEqual(meta["lean_status"],"NOT_EXECUTED")
        for field in ("originalBase","originalTreated","approximateBase","approximateTreated"):
            self.assertIn("  "+field+" := fun t y => ",source)
        self.assertIn("property_budget_after_pipeline payload propertyTables external_checked receipts_checked",source)

    def test_independent_consumer_imports(self):
        path=ROOT/"verification/research/composition/property_budget_verifier.py"
        names=[n.module or "" for n in ast.walk(ast.parse(path.read_text(encoding="utf-8")))
               if isinstance(n,ast.ImportFrom)]
        self.assertFalse(any("engines." in n or n in ("property_budget_producer","property_budget_executor")
                             for n in names))

if __name__=="__main__":
    unittest.main()
