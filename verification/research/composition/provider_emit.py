"""Checked numeric graph -> literal Lean source candidate, not compiler evidence.

Reuse the existing finite source emitter, including its 1..2 dimension bound
and explicitly normalized infeasible extensions. Reflect the four supplied
matrices and two complete tables from the independently verified receipts.
No user-controlled Lean text is evaluated, and no origin is authenticated.
"""
from hashlib import sha256
from permansson_app.finite_world import exact_result
from permansson_app.proof.finite_emit import input_definition, rational_expr, MAX_DIM
from permansson_app.proof.control_emit import _fin_case, _nat_case, _finset
from .contracts import WorkBudget, bounded_json, require
from .finite_subject import parse_finite_subject, MAX_RECEIPT_BYTES
from .provider_verifier import verify_providers

MODULE="PermanssonResearch.Composition.ReifiedFiniteProvider"
MAX_SOURCE_BYTES=512*1024
ROLES=("k0","k1","a0","a1")
SOURCE_NAMES=("baseInput","treatedInput","approxBaseInput","approxTreatedInput")
MATRIX_NAMES=("matrix0","matrix1","approxMatrix0","approxMatrix1")

def _target_held_fixed(target, indent):
    """Prove the declared unchanged primitive by definitional equality.

    The verifier has already checked the corresponding literal source
    primitives; Lean still checks equality of the reflected fields.
    """
    if target == "both":
        return [indent + "· trivial"]
    args = {"alpha": "s x a xp sp", "update": "s x a"}[target]
    return [indent + "· intro " + args, indent + "  rfl"]


def emit_provider_source(raw, receipt):
    checked=verify_providers(raw,receipt,WorkBudget())
    subject=parse_finite_subject(raw)
    require(1<=subject.horizon<=6,"literal survival reflection supports 1..6 transitions")
    dims=(len(subject.models[0].strategic),len(subject.models[0].world),len(subject.models[0].actions))
    require(all(1<=n<=MAX_DIM for n in dims),"literal source limited to 1..2 per dimension")
    ns,nx,na=dims
    N=ns*nx
    # Use the literal finite cardinality for the matrix and table proofs.
    # Fin N is definitionally Fin (ns * nx) at these concrete dimensions.
    dim=str(N)
    nodes={n["id"]:n["provider_receipt"] for n in bounded_json(receipt,MAX_RECEIPT_BYTES)["nodes"]}
    lines=[
        "import PermanssonResearch.Composition.FiniteProviderPipeline",
        "import Mathlib.Tactic", "",
        "/-! Literal staged finite-provider composition. Numeric verification is not Lean execution.",
        "    Only the finite realized-model scope is claimed, not external identification. -/",
        "namespace "+MODULE,
        "open PermanssonResearch.Composition",
        "open PermanssonResearch.ApplicationBridge",
        "open PermanssonResearch.ApplicationBridge.ControlTableReceipt",
        "open PermanssonResearch.ApplicationBridge.MenuReceipt",
        "open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt",
        "open PermanssonResearch.ReverseSolver",
        "set_option autoImplicit false",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 0", ""]
    extensions={}
    for role,name,matrix_name in zip(ROLES,SOURCE_NAMES,MATRIX_NAMES):
        emitted,d,ext=input_definition(subject.model(role),name)
        require(d==dims,"reflected dimensions mismatch")
        extensions[role]=ext
        lines+=emitted+[""]
        rows=nodes[role]["kernel"]
        body=_fin_case("i",[_fin_case("j",[rational_expr(exact_result(v,probability=True))
                                        for v in row],N) for row in rows],N)
        lines += [f"def {matrix_name} : RationalMarkovMatrix {dim} where",
                  f"  entry := fun i j => {body}",
                  "  entry_nonneg := by",
                  "    decide +kernel",
                  "  row_sum_one := by",
                  "    decide +kernel", ""]
    survival=nodes["survival"]
    for name,key in (("baseTable","baseline_survival"),("treatedTable","treated_survival")):
        body=_nat_case("t",[_fin_case("y",[rational_expr(exact_result(v,probability=True))
                          for v in row],N) for row in survival[key]],"(0 : ℚ)")
        lines.append(f"def {name} : ℕ → Fin {dim} → ℚ := fun t y => {body}")
    cq1,tr=nodes["cq1"],nodes["transport"]
    fs=lambda items:_finset([subject.states.index(y) for y in items],N)
    target={"alpha":"alpha","U":"update","alpha+U":"both"}[subject.target]
    eta=rational_expr(subject.eta)
    kappa=rational_expr(exact_result(cq1["uniform_margin"],probability=True))
    d0=rational_expr(exact_result(tr["delta_baseline"],probability=True))
    dJ=rational_expr(exact_result(tr["delta_intervention"],probability=True))
    margin=rational_expr(exact_result(tr["transported_margin"]))
    lines += ["",f"def subject : FiniteProviderSubject {ns} {nx} {na} where",
              "  base := baseInput","  treated := treatedInput",
              "  approxBase := approxBaseInput","  approxTreated := approxTreatedInput",
              f"  target := .{target}",f"  region := {fs(subject.region)}",
              f"  basin := {fs(subject.basin)}",f"  comparison := {fs(subject.comparison)}",
              f"  propertySet := {fs(subject.property_set)}",f"  horizon := {subject.horizon}",
              f"  eta := {eta}",f"  kappa := {kappa}",
              f"  firstStart := {subject.states.index(subject.comparison[0])}",
              f"  secondStart := {subject.states.index(subject.comparison[1])}","",
              f"def payload : FiniteProviderPayload {ns} {nx} {na} where",
              "  subject := subject",
              "  receipt := {",
              "    K0 := matrix0",
              "    K1 := matrix1",
              "    A0 := approxMatrix0",
              "    A1 := approxMatrix1",
              "    baseTable := baseTable",
              "    treatedTable := treatedTable",
              f"    delta0 := {d0}",
              f"    deltaJ := {dJ} }}","",
              "theorem original_checked : originalAdmissible subject := by",
              f"  change sourcePairAdmissible .{target} baseInput treatedInput",
              "  refine ⟨?_, ?_⟩",
              "  · exact ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩",
              *_target_held_fixed(target, "  "), "",
              "theorem approximate_checked : approximateAdmissible subject := by",
              "  change HeldFixed baseInput approxBaseInput ∧ HeldFixed baseInput approxTreatedInput ∧",
              f"    sourcePairAdmissible .{target} approxBaseInput approxTreatedInput",
              "  refine ⟨?_, ?_, ?_⟩",
              "  · exact ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩",
              "  · exact ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩",
              "  · refine ⟨?_, ?_⟩",
              "    · exact ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩",
              *_target_held_fixed(target, "    "), "",
              "theorem matrix_checked : MatrixChecks payload := by",
              "  unfold MatrixChecks","  decide +kernel","",
              "theorem survival_checked : SurvivalChecks payload := by",
              "  unfold SurvivalChecks","  decide +kernel","",
              "theorem cq1_checked : CQ1ReceiptValid payload := by",
              "  unfold CQ1ReceiptValid","  decide +kernel","",
              "theorem transport_checked : TransportReceiptValid payload := by",
              "  unfold TransportReceiptValid","  decide +kernel","",
              "theorem external_checked (i : Fin 4) : providerExternal payload i := by",
              "  fin_cases i","  · trivial","  · trivial",
              "  · exact original_checked","  · exact approximate_checked","",
              "theorem receipts_checked (i : Fin 4) : providerReceiptValid payload i := by",
              "  fin_cases i","  · exact matrix_checked","  · exact survival_checked",
              "  · exact cq1_checked","  · exact transport_checked","",
              "theorem composed : (SurvivalGuarantee payload ∧ CQ1Guarantee payload) ∧",
              "    TransportGuarantee payload :=",
              "  finite_provider_final payload external_checked receipts_checked","",
              "theorem literal_margin : subject.kappa - env payload.receipt.delta0 subject.horizon -",
              f"    env payload.receipt.deltaJ subject.horizon = {margin} := by",
              "  decide +kernel","",
              "end "+MODULE,""]
    names=["original_checked","approximate_checked","matrix_checked","survival_checked","cq1_checked",
           "transport_checked","external_checked","receipts_checked","composed","literal_margin"]
    qualified=[MODULE+"."+n for n in names]
    for name in qualified:
        lines += ["#check @"+name,"#print axioms "+name]
    lines.append("")
    source="\n".join(lines)
    data=source.encode("utf-8")
    require(len(data)<=MAX_SOURCE_BYTES,"generated source byte limit")
    metadata={"format":"Permansson.Research.FiniteProviderLeanSourceCandidate.v1",
              "request_identity":subject.identity(),"request_bytes_sha256":sha256(raw).hexdigest(),
              "receipt_bytes_sha256":sha256(receipt).hexdigest(),"checked_receipt_sha256":checked["receipt_sha256"],
              "source_sha256":sha256(data).hexdigest(),"theorem_qualified_names":qualified,
              "p_u_infeasible_normalized_extensions":extensions,
              "scope":{"ns":ns,"nx":nx,"na":na,"joint_states":N,"horizon":subject.horizon,
                       "comparison_indices":[subject.states.index(y) for y in subject.comparison],
                       "target":subject.target,"interpretation":"FINITE_REALIZED_MODEL_ONLY"},
              "lean_status":"NOT_EXECUTED","origin_authenticated":False,
              "independent_acceptance":False,"empirical_identification":"NOT_IDENTIFIED"}
    return source,metadata
