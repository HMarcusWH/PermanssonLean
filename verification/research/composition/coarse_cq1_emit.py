"""Fixed source-bound R4b literal probe. No generic reflection-scope expansion."""
from hashlib import sha256
import json
from permansson_app.identity import canonical_bytes,rational_text
from permansson_app.finite_world import exact_result
from permansson_app.proof.finite_emit import rational_expr
from permansson_app.proof.control_emit import _fin_case
from .contracts import require
from .quotient_contracts import QuotientWorkBudget
from .coarse_cq1_contracts import parse_request
from .coarse_cq1_verifier import verify_coarse_cq1

MODULE="PermanssonResearch.Composition.ReifiedCoarseCQ1"
NAMES=("literal_coarse_feasibility","literal_coarse_primitives","literal_coarse_matrices",
       "literal_coarse_witnesses","literal_margin_and_eta","literal_pair_correspondence")

def emit_coarse_cq1_source(raw,wire):
    # Generate only the coarse probe; the source-bound driver separately
    # reconstructs and combines the pinned R4a fine probe. No input Lean text.
    checked=verify_coarse_cq1(raw,wire,QuotientWorkBudget())
    obj,upraw,c=parse_request(raw)
    got=json.loads(wire)
    q=c.quotient
    require(all((len(m.strategic),len(m.world),len(m.actions))==(1,3,2) for m in c.models),
            "fixed coarse literal probe supports 1x3 with two actions")
    rat=lambda v:rational_expr(exact_result(v,probability=True))
    def nest(values,dimensions,variables):
        if not dimensions:
            return rat(values)
        return _fin_case(variables[0],[nest(x,dimensions[1:],variables[1:]) for x in values],dimensions[0])
    def conjunction(name,clauses):
        return ["theorem "+name+" :","  "+" ∧\n  ".join(clauses)+" := by","  decide +kernel",""]
    names=("coarseSource0","coarseSource1","coarseSourceA0","coarseSourceA1")
    fields=("K0","K1","A0","A1")
    lines=["","namespace "+MODULE,
           "open PermanssonResearch.Composition",
           "open PermanssonResearch.Composition.QuotientFixture",
           "open PermanssonResearch.Composition.CoarseCQ1Fixture",
           "open PermanssonResearch.ApplicationBridge.ControlTableReceipt",
           "set_option maxRecDepth 8192","set_option maxHeartbeats 0",""]
    clauses=[]
    for model,name in zip(c.models,names):
        S,X,A=model.strategic,model.world,model.actions
        require(all(model.feasible[u,x]==A for u in S for x in X),"fixed coarse feasible support")
        vals=lambda seq:[rational_text(v) for v in seq]
        alpha=[[vals(model.alpha[u,x]) for x in X] for u in S]
        world=[[[vals(model.P[u,x,a]) for a in A] for x in X] for u in S]
        update=[[[[vals(model.U[u,x,a,xp]) for xp in X] for a in A] for x in X] for u in S]
        clauses.extend([
            f"(∀ (s : Fin 1) (x : Fin 3) (a : Fin 2), {name}.alpha s x a = "+nest(alpha,(1,3,2),("s","x","a"))+")",
            f"(∀ (s : Fin 1) (x : Fin 3) (a : Fin 2) (xp : Fin 3), {name}.world s x a xp = "+nest(world,(1,3,2,3),("s","x","a","xp"))+")",
            f"(∀ (s : Fin 1) (x : Fin 3) (a : Fin 2) (xp : Fin 3) (sp : Fin 1), {name}.update s x a xp sp = "+nest(update,(1,3,2,3,1),("s","x","a","xp","sp"))+")",
        ])
    lines += ["theorem literal_coarse_feasibility (s : Fin 1) (x : Fin 3) (a : Fin 2) :",
              "  coarseSource0.feasible s x a ∧ coarseSource1.feasible s x a ∧",
              "    coarseSourceA0.feasible s x a ∧ coarseSourceA1.feasible s x a := by",
              "  exact ⟨trivial,trivial,trivial,trivial⟩",""]
    lines += conjunction("literal_coarse_primitives",clauses)
    clauses=[]
    for name,field,node in zip(names,fields,got["nodes"][:4]):
        K=node["provider_receipt"]["kernel"]
        body=nest(K,(3,3),("i","j"))
        clauses += [f"(∀ (i j : Fin 3), (inducedMatrix {name}).entry i j = "+body+")",
                    f"(∀ (i j : Fin 3), sixQuotient.{field}.entry i j = "+body+")"]
    lines += conjunction("literal_coarse_matrices",clauses)
    original,approx=got["nodes"][4:]
    starts=original["coarse_comparison_witnesses"]
    require(starts==approx["coarse_comparison_witnesses"],"coarse witness mismatch")
    a,b=(q.coarse_states.index(tuple(y)) for y in starts)
    lines += conjunction("literal_coarse_witnesses",[
        "coarseInputs.firstStart = "+str(a),"coarseInputs.secondStart = "+str(b),
        "coarseInputs.firstStart ≠ coarseInputs.secondStart"])
    lines += conjunction("literal_margin_and_eta",[
        "sixQuotient.originalMargin = "+rat(original["finite_margin"]),
        "sixQuotient.approximateMargin = "+rat(approx["finite_margin"]),
        "sixSubject.eta = "+rat(original["coarse_receipt"]["eta"]),
        "inheritedApproxEta sixPayload = "+rat(approx["coarse_receipt"]["eta"]),
        "sixSubject.target = ."+{"alpha":"alpha","U":"update","alpha+U":"both"}[q.upstream.target]])
    lines += ["theorem literal_pair_correspondence :",
              "    CoarseCQ1Guarantee sixPayload sixQuotient coarseInputs :=",
              "  coarse_composed.2","",
              "end "+MODULE,""]
    names=[MODULE+"."+n for n in NAMES]
    for name in names:
        lines += ["#check @"+name,"#print axioms "+name]
    lines.append("")
    source="import PermanssonResearch.Composition.CoarseCQ1Fixtures\n"+"\n".join(lines)
    data=source.encode("utf-8")
    require(len(data)<=1024*1024,"coarse generated source byte limit")
    return source,{"format":"Permansson.Research.CoarseCQ1LeanSourceCandidate.v1",
                   "request_bytes_sha256":sha256(raw).hexdigest(),
                   "receipt_bytes_sha256":sha256(wire).hexdigest(),
                   "checked_receipt_sha256":checked["receipt_sha256"],
                   "upstream_request_bytes_sha256":sha256(upraw).hexdigest(),
                   "source_sha256":sha256(data).hexdigest(),
                   "theorem_qualified_names":names,"scope":"FIXED_STATIC_1x3_COARSE_SOURCE_ONLY",
                   "lean_status":"NOT_EXECUTED","origin_authenticated":False,
                   "independent_acceptance":False,"empirical_identification":"NOT_IDENTIFIED"}
