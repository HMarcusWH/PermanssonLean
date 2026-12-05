"""Emit an R3 literal proof candidate on the exact existing R1/R2 source.

A separate bounded source-emission/audit stage, not OS whole-run isolation
or a compiler result. No user-controlled Lean text is accepted.
"""
from hashlib import sha256
from permansson_app.identity import canonical_bytes
from permansson_app.finite_world import exact_result
from permansson_app.proof.finite_emit import rational_expr
from permansson_app.proof.control_emit import _fin_case, _nat_case
from .contracts import WorkBudget, require
from .finite_subject import bounded_provider_json
from .provider_emit import emit_provider_source, MODULE as UPSTREAM_MODULE
from .property_budget_contracts import parse_request, MAX_R3_RECEIPT
from .property_budget_verifier import verify_property_budget

MODULE="PermanssonResearch.Composition.ReifiedPropertyBudget"
MAX_SOURCE_BYTES=768*1024
NAMES=("property_tables_checked","property_values_checked","property_budgets_checked",
       "composed_property_budget")

def emit_property_budget_source(raw, receipt):
    checked=verify_property_budget(raw,receipt,WorkBudget())
    _,upraw,subject=parse_request(raw)
    obj=bounded_provider_json(receipt,MAX_R3_RECEIPT)
    upstream,meta=emit_provider_source(upraw,canonical_bytes(obj["upstream_receipt"]))
    n=len(subject.states)
    lines=["", "namespace "+MODULE,
           "open PermanssonResearch.Composition",
           "open "+UPSTREAM_MODULE,
           "set_option autoImplicit false", "set_option maxRecDepth 8192",
           "set_option maxHeartbeats 0", "",
           f"def propertyTables : PrefixBudgetTables {n} where"]
    for node,prefix in zip(obj["nodes"],("Base","Treated")):
        result=node["result"]
        # The two roles are kept separate; all four tables are literal.
        for key,field in (("original_table","original"+prefix),
                          ("approximate_table","approximate"+prefix)):
            table=result[key]
            body=_nat_case("t",[_fin_case("y",[rational_expr(exact_result(v,probability=True))
                             for v in row],n) for row in table],"(0 : ℚ)")
            lines.append(f"  {field} := fun t y => {body}")
    lines += ["",
              "theorem property_tables_checked : checkPropertyTables payload propertyTables = true := by",
              "  decide +kernel", "",
              "theorem property_values_checked : PropertyTableGuarantee payload propertyTables :=",
              "  checked_property_tables payload propertyTables (checked_matrices payload matrix_checked) property_tables_checked", "",
              "theorem property_budgets_checked : PropertyBudgetGuarantee payload :=",
              "  checked_property_budgets payload (checked_matrices payload matrix_checked) transport_checked", "",
              "theorem composed_property_budget :",
              "    ((SurvivalGuarantee payload ∧ CQ1Guarantee payload) ∧ TransportGuarantee payload) ∧",
              "      (PropertyTableGuarantee payload propertyTables ∧ PropertyBudgetGuarantee payload) :=",
              "  property_budget_after_pipeline payload propertyTables external_checked receipts_checked property_tables_checked", "",
              "end "+MODULE, ""]
    names=[MODULE+"."+name for name in NAMES]
    for name in names:
        lines += ["#check @"+name,"#print axioms "+name]
    lines.append("")
    source="import PermanssonResearch.Composition.PrefixPropertyBudget\n"+upstream+"\n".join(lines)
    data=source.encode("utf-8")
    require(len(data)<=MAX_SOURCE_BYTES,"R3 generated source byte limit")
    return source,{"format":"Permansson.Research.PrefixPropertyBudgetLeanSourceCandidate.v1",
                   "request_bytes_sha256":sha256(raw).hexdigest(),
                   "receipt_bytes_sha256":sha256(receipt).hexdigest(),
                   "checked_receipt_sha256":checked["receipt_sha256"],
                   "upstream_source_sha256":meta["source_sha256"],
                   "upstream_request_bytes_sha256":meta["request_bytes_sha256"],
                   "source_sha256":sha256(data).hexdigest(),
                   "theorem_qualified_names":meta["theorem_qualified_names"]+names,
                   "scope":meta["scope"],"lean_status":"NOT_EXECUTED",
                   "origin_authenticated":False,"independent_acceptance":False,
                   "empirical_identification":"NOT_IDENTIFIED"}
