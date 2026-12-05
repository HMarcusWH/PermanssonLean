"""Actual local-provider and independent composition controls, neutral fixture only."""
from copy import deepcopy
from fractions import Fraction
import ast
import json
from pathlib import Path
import sys
import unittest

ROOT=Path(__file__).resolve().parents[2]
APP=ROOT/"apps/permansson/application-successor/src"
for path in (ROOT,APP):
    if str(path) not in sys.path:
        sys.path.insert(0,str(path))

from verification.research.composition.contracts import WorkBudget,digest,canonical_bytes
from verification.research.composition.finite_subject import parse_finite_subject
from verification.research.composition.provider_registry import GRAPH,wire_registry
from verification.research.composition.provider_receipts import propose_providers
from verification.research.composition.provider_verifier import verify_providers
from verification.research.composition.provider_executor import execute_providers
from verification.research.composition.provider_emit import emit_provider_source, _target_held_fixed
from permansson_app.receipts.cq1_transport import check_cq1_transport
from permansson_app.errors import AppError

HERE=Path(__file__).parent
FIX=json.loads((HERE/"composition/provider_fixtures.json").read_text(encoding="utf-8"))

def request():
    return deepcopy(FIX["three_state"])

def raw(obj):
    return canonical_bytes(obj)

def candidate(obj):
    return json.loads(propose_providers(raw(obj),WorkBudget()))

def rehash(node):
    node["receipt_sha256"]=digest({k:v for k,v in node.items() if k!="receipt_sha256"})

class ProviderCompositionTests(unittest.TestCase):
    def reject_request(self,obj):
        with self.assertRaises(AppError):
            execute_providers(raw(obj))

    def reject_receipt(self,obj,receipt):
        with self.assertRaises(AppError):
            verify_providers(raw(obj),raw(receipt),WorkBudget())

    def test_exact_provider_pipeline(self):
        data,checked=execute_providers(raw(request()))
        self.assertEqual(checked["status"],"VERIFIED_EXACT_RATIONAL_CANDIDATE")
        self.assertEqual(checked["checked_nodes"],FIX["expected"]["checked_nodes"])
        nodes={n["id"]:n for n in json.loads(data)["nodes"]}
        self.assertEqual(nodes["k0"]["provider_receipt"]["kernel"],FIX["expected"]["baseline_kernel"])
        self.assertEqual(nodes["k1"]["provider_receipt"]["kernel"],FIX["expected"]["treated_kernel"])
        self.assertEqual(nodes["cq1"]["guarantee"]["margin"],"1")
        tr=nodes["transport"]["provider_receipt"]
        for k in ("delta_baseline","delta_intervention","transported_eta","transported_margin"):
            self.assertEqual(tr[k],FIX["expected"][k])
        self.assertEqual(tr["cq1_receipt"],nodes["cq1"]["provider_receipt"])
        self.assertEqual(tr["direct_approximate_check"]["uniform_margin"],"4/5")
        self.assertEqual(tr["direct_approximate_check"]["min_region_survival"],"9/10")

    def test_fixed_graph_and_registry(self):
        manifest=json.loads((ROOT/"research/post_v201/composition/finite_provider_rules.v1.json").read_text())
        self.assertEqual(wire_registry(),manifest)
        self.assertFalse(manifest["active"])
        self.assertEqual(tuple(n[0] for n in GRAPH),("k0","k1","a0","a1","survival","cq1","transport"))

    def test_shared_budget(self):
        need=sum(2*(1+len(p)) for _,_,p in GRAPH)
        self.assertEqual(need,FIX["expected"]["shared_work"])
        with self.assertRaises(AppError):
            execute_providers(raw(request()),work_limit=need-1)
        self.assertEqual(execute_providers(raw(request()),work_limit=need)[1]["checked_nodes"],7)

    def test_wrong_order(self):
        d=request(); r=candidate(d); r["nodes"][0],r["nodes"][1]=r["nodes"][1],r["nodes"][0]
        self.reject_receipt(d,r)

    def test_missing_node(self):
        d=request(); r=candidate(d); r["nodes"].pop(2)
        self.reject_receipt(d,r)

    def test_duplicate_node(self):
        d=request(); r=candidate(d); r["nodes"][2]=deepcopy(r["nodes"][0])
        self.reject_receipt(d,r)

    def test_cycle(self):
        d=request(); r=candidate(d); r["nodes"][-1]["parents"]=["transport"]
        rehash(r["nodes"][-1]); self.reject_receipt(d,r)

    def test_missing_premise(self):
        d=request(); r=candidate(d); r["nodes"][-1]["parent_receipts"].pop()
        rehash(r["nodes"][-1]); self.reject_receipt(d,r)

    def test_survival_is_not_cq1(self):
        d=request(); r=candidate(d)
        r["nodes"][5]["provider_receipt"]=deepcopy(r["nodes"][4]["provider_receipt"])
        rehash(r["nodes"][5]); self.reject_receipt(d,r)

    def test_same_size_wrong_matrix(self):
        d=request(); r=candidate(d)
        r["nodes"][0]["provider_receipt"]["kernel"]=deepcopy(r["nodes"][1]["provider_receipt"]["kernel"])
        rehash(r["nodes"][0]); self.reject_receipt(d,r)

    def test_changed_state_order(self):
        d=request(); r=candidate(d); r["nodes"][0]["provider_receipt"]["states"].reverse()
        rehash(r["nodes"][0]); self.reject_receipt(d,r)

    def test_changed_property(self):
        d=request(); r=candidate(d); d["transport"]["cq1"]["property_set"].reverse()
        self.reject_receipt(d,r)

    def test_changed_horizon_individually_valid(self):
        d=request(); other=request(); other["transport"]["cq1"]["horizon"]=2
        foreign=candidate(other)
        self.assertEqual(check_cq1_transport(other["transport"],foreign["nodes"][-1]["provider_receipt"])["status"],"PASS")
        self.reject_receipt(d,foreign)

    def test_incomplete_comparison(self):
        d=request(); d["transport"]["cq1"]["comparison"].pop()
        self.reject_request(d)

    def test_region_and_basin_change(self):
        d=request(); r=candidate(d); d["transport"]["cq1"]["region"].append(["q","s2"])
        self.reject_receipt(d,r)

    def test_held_fixed_world(self):
        d=request(); p=d["transport"]["approximate"]["baseline"]["P"][0]
        p["weights"]={"s0":"0","s1":"1","s2":"0"}
        self.reject_request(d)

    def test_wrong_target(self):
        d=request(); d["transport"]["cq1"]["intervention"]["target"]="U"
        self.reject_request(d)

    def test_noncanonical_rational(self):
        d=request(); d["transport"]["cq1"]["baseline"]["alpha"][0]["weights"]["a0"]="2/2"
        self.reject_request(d)

    def test_no_certificate_on_equal_pair(self):
        d=request(); q=d["transport"]["cq1"]
        q["intervention"]["treated"]=deepcopy(q["baseline"])
        self.reject_request(d)

    def test_transport_margin_nonpositive(self):
        d=request(); a=d["transport"]["approximate"]
        a["baseline"]=deepcopy(d["transport"]["cq1"]["intervention"]["treated"])
        a["treated"]=deepcopy(d["transport"]["cq1"]["baseline"])
        self.reject_request(d)

    def test_wrong_embedded_certificate(self):
        d=request(); r=candidate(d)
        r["nodes"][-1]["provider_receipt"]["cq1_receipt"]["uniform_margin"]="1/2"
        rehash(r["nodes"][-1]); self.reject_receipt(d,r)

    def test_rehashed_false_margin(self):
        d=request(); r=candidate(d)
        r["nodes"][-1]["provider_receipt"]["transported_margin"]="1"
        r["nodes"][-1]["guarantee"]["margin_lower_bound"]="1"
        rehash(r["nodes"][-1]); self.reject_receipt(d,r)

    def test_wrong_budget_role(self):
        d=request(); r=candidate(d)
        r["nodes"][-1]["guarantee"]["baseline_budget"]["delta"]="0"
        rehash(r["nodes"][-1]); self.reject_receipt(d,r)

    def test_source_reference_tamper(self):
        d=request(); r=candidate(d)
        r["nodes"][0]["provider"]["checker"]["git_blob"]="0"*40
        rehash(r["nodes"][0]); self.reject_receipt(d,r)

    def test_forged_proof_and_origin(self):
        d=request(); r=candidate(d)
        for k,v in (("lean_status","KERNEL_CHECKED"),("origin_authenticated",True),
                    ("scientific_claims_verified",True),("independent_acceptance",True)):
            bad=deepcopy(r); bad[k]=v; self.reject_receipt(d,bad)

    def test_no_external_assumption_flag(self):
        d=request(); d["premises_verified"]=True
        self.reject_request(d)

    def test_unsupported_registry_and_horizon(self):
        d=request(); d["registry"]="external"
        self.reject_request(d)
        d=request(); d["transport"]["cq1"]["horizon"]=7
        self.reject_request(d)

    def test_independent_consumer_imports(self):
        path=HERE/"composition/provider_verifier.py"
        tree=ast.parse(path.read_text())
        names=[n.module or "" for n in ast.walk(tree) if isinstance(n,ast.ImportFrom)]
        self.assertFalse(any("engines." in n or n in ("provider_receipts","provider_executor") for n in names))

    def test_numeric_only(self):
        _,checked=execute_providers(raw(request()))
        self.assertEqual(checked["lean_status"],"NOT_EXECUTED")
        self.assertEqual(checked["empirical_identification"],"NOT_IDENTIFIED")
        self.assertFalse(checked["origin_authenticated"])

    def test_literal_source_candidate(self):
        d=raw(deepcopy(FIX["reified_four_state"]))
        receipt,checked=execute_providers(d)
        source,meta=emit_provider_source(d,receipt)
        for name in ("matrix0", "matrix1", "approxMatrix0", "approxMatrix1"):
            self.assertIn(f"def {name} : RationalMarkovMatrix 4 where",source)
        self.assertEqual(source.count("  entry_nonneg := by\n    decide +kernel"),4)
        self.assertEqual(source.count("  row_sum_one := by\n    decide +kernel"),4)
        self.assertIn("def baseTable : ℕ → Fin 4 → ℚ",source)
        self.assertIn("def treatedTable : ℕ → Fin 4 → ℚ",source)
        self.assertIn("def payload : FiniteProviderPayload 2 2 2",source)
        self.assertIn("  receipt := {\n    K0 := matrix0\n    K1 := matrix1",source)
        self.assertIn("change sourcePairAdmissible .alpha baseInput treatedInput",source)
        self.assertIn("sourcePairAdmissible .alpha approxBaseInput approxTreatedInput",source)
        self.assertIn("fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl",source)
        self.assertEqual(source.count("#print axioms "),10)
        self.assertEqual(_target_held_fixed("alpha","  "),["  · intro s x a xp sp","    rfl"])
        self.assertEqual(_target_held_fixed("update","  "),["  · intro s x a","    rfl"])
        self.assertEqual(_target_held_fixed("both","  "),["  · trivial"])
        self.assertIn("finite_provider_final payload external_checked receipts_checked",source)
        self.assertEqual(len(meta["theorem_qualified_names"]),10)
        self.assertEqual(meta["scope"]["joint_states"],4)
        self.assertEqual(meta["lean_status"],"NOT_EXECUTED")
        self.assertEqual(meta["checked_receipt_sha256"],checked["receipt_sha256"])
        self.assertEqual(json.loads(receipt)["nodes"][-1]["guarantee"]["margin_lower_bound"],"4/5")

    def test_emitter_dimension_scope(self):
        d=raw(request()); receipt,_=execute_providers(d)
        with self.assertRaises(AppError):
            emit_provider_source(d,receipt)

    def test_emitter_rejects_tampered_receipt(self):
        d=raw(deepcopy(FIX["reified_four_state"]))
        receipt,_=execute_providers(d)
        obj=json.loads(receipt)
        obj["nodes"][0]["provider_receipt"]["kernel"][0]=["0","1","0","0"]
        rehash(obj["nodes"][0])
        with self.assertRaises(AppError):
            emit_provider_source(d,raw(obj))


    def test_strict_inner_scope_types(self):
        d=request(); r=candidate(d)
        bad=deepcopy(r); bad["nodes"][-1]["provider_receipt"]["scientific_claims_verified"]=0
        rehash(bad["nodes"][-1]); self.reject_receipt(d,bad)
        bad=deepcopy(r); bad["nodes"][4]["provider_receipt"]["horizon"]=True
        rehash(bad["nodes"][4]); self.reject_receipt(d,bad)

    def test_deep_wire_structure(self):
        d=request(); value="x"
        for _ in range(30):
            value=[value]
        d["transport"]["cq1"]["baseline"]["alpha"][0]["weights"]["a0"]=value
        self.reject_request(d)


if __name__=="__main__":
    unittest.main()
