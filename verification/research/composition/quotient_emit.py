"""Literal R4a source candidate; reuse R3 reflection without widening its dimensions."""
from hashlib import sha256
from permansson_app.identity import canonical_bytes
from permansson_app.finite_world import exact_result
from permansson_app.proof.finite_emit import rational_expr
from permansson_app.proof.control_emit import _fin_case, _nat_case, _finset
from .contracts import require
from .finite_subject import bounded_provider_json
from .property_budget_emit import emit_property_budget_source, MODULE as R3_MODULE
from .quotient_contracts import parse_request, MAX_RECEIPT, QuotientWorkBudget
from .quotient_verifier import verify_exact_quotient

MODULE="PermanssonResearch.Composition.ReifiedExactQuotient"
MAX_SOURCE_BYTES=1024*1024
NAMES=("quotient_checked","quotient_composed","coarse_comparison_count","literal_finite_margins")

def emit_exact_quotient_source(raw,receipt):
    checked=verify_exact_quotient(raw,receipt,QuotientWorkBudget())
    obj,upraw,q=parse_request(raw)
    got=bounded_provider_json(receipt,MAX_RECEIPT)
    upstream,meta=emit_property_budget_source(upraw,canonical_bytes(got["upstream_receipt"]))
    maps=obj["quotient"]
    ns,nx=len(q.upstream.models[0].strategic),len(q.upstream.models[0].world)
    ms,mx=len(maps["strategic_states"]),len(maps["world_states"])
    n=len(q.coarse_states)
    rat=lambda v:rational_expr(exact_result(v,probability=True))
    lines=["","namespace "+MODULE,
           "open PermanssonResearch.Composition",
           "open PermanssonResearch.Composition.ReifiedFiniteProvider",
           "open "+R3_MODULE,
           "open PermanssonResearch.ReverseSolver",
           "set_option autoImplicit false","set_option maxRecDepth 8192",
           "set_option maxHeartbeats 0",""]
    results=[x["result"] for x in got["nodes"][:4]]
    for name,row in zip(("coarse0","coarse1","coarseA0","coarseA1"),results):
        body=_fin_case("i",[_fin_case("j",[rat(v) for v in r],n) for r in row["coarse_kernel"]],n)
        lines += [f"def {name} : RationalMarkovMatrix {n} where",
                  f"  entry := fun i j => {body}","  entry_nonneg := by decide +kernel",
                  "  row_sum_one := by decide +kernel",""]
    for name,key in (("coarseRegionTables","coarse_region_table"),("coarsePropertyTables","coarse_property_table")):
        lines.append(f"def {name} : PrefixBudgetTables {n} where")
        for field,row in zip(("originalBase","originalTreated","approximateBase","approximateTreated"),results):
            body=_nat_case("t",[_fin_case("y",[rat(v) for v in r],n) for r in row[key]],"(0 : ℚ)")
            lines.append(f"  {field} := fun t y => {body}")
        lines.append("")
    sidx=[maps["strategic_states"].index(maps["strategic_map"][s]) for s in q.upstream.models[0].strategic]
    xidx=[maps["world_states"].index(maps["world_map"][x]) for x in q.upstream.models[0].world]
    m=got["nodes"][4]["result"]
    lines += [f"def quotientData : ExactQuotientData {ns} {nx} {ms} {mx} where",
              "  strategicMap := fun i => "+_fin_case("i",list(map(str,sidx)),ns),
              "  worldMap := fun i => "+_fin_case("i",list(map(str,xidx)),nx),
              "  K0 := coarse0","  K1 := coarse1","  A0 := coarseA0","  A1 := coarseA1",
              "  region := "+_finset(list(q.coarse_region),n),
              "  basin := "+_finset(list(q.coarse_basin),n),
              "  comparison := "+_finset(list(q.comparison_image),n),
              "  propertySet := "+_finset(list(q.coarse_property),n),
              "  regionTables := coarseRegionTables","  propertyTables := coarsePropertyTables",
              "  originalMargin := "+rat(m["original"]["finite_margin"]),
              "  approximateMargin := "+rat(m["approximate"]["finite_margin"]),"",
              "theorem quotient_checked : checkExactQuotient payload quotientData = true := by",
              "  decide +kernel","",
              "theorem quotient_composed : ComposedR4Guarantee payload propertyTables quotientData :=",
              "  quotient_after_pipeline payload propertyTables quotientData external_checked receipts_checked property_tables_checked quotient_checked","",
              f"theorem coarse_comparison_count : quotientData.comparison.card = {len(q.comparison_image)} := by",
              "  decide +kernel","",
              "theorem literal_finite_margins : quotientData.originalMargin = "+rat(m["original"]["finite_margin"])+" ∧",
              "    quotientData.approximateMargin = "+rat(m["approximate"]["finite_margin"])+" := by",
              "  decide +kernel","","end "+MODULE,""]
    names=[MODULE+"."+n for n in NAMES]
    for name in names:
        lines += ["#check @"+name,"#print axioms "+name]
    lines.append("")
    source="import PermanssonResearch.Composition.QuotientPropertyTransport\n"+upstream+"\n".join(lines)
    data=source.encode("utf-8")
    require(len(data)<=MAX_SOURCE_BYTES,"R4 generated source byte limit")
    return source,{"format":"Permansson.Research.ExactQuotientLeanSourceCandidate.v1",
                   "request_bytes_sha256":sha256(raw).hexdigest(),
                   "receipt_bytes_sha256":sha256(receipt).hexdigest(),
                   "checked_receipt_sha256":checked["receipt_sha256"],
                   "upstream_source_sha256":meta["source_sha256"],
                   "source_sha256":sha256(data).hexdigest(),
                   "theorem_qualified_names":meta["theorem_qualified_names"]+names,
                   "scope":meta["scope"],"lean_status":"NOT_EXECUTED",
                   "origin_authenticated":False,"independent_acceptance":False,
                   "empirical_identification":"NOT_IDENTIFIED"}
