import PermanssonResearch.Composition.CQ1TransportBinding

/-! The finite-provider graph is closed: bound matrices -> retention ->
complete CQ-1 -> transported certificate. The four matrix roles remain
separate. External source admissibility proofs and receipt predicates are
not synthesized by the graph. -/
namespace PermanssonResearch.Composition
set_option autoImplicit false

variable {ns nx na : ℕ}

def providerParents (i : Fin 4) : Finset (Fin 4) :=
  if i = 0 then ∅ else if i = 1 then {0}
  else if i = 2 then {0,1} else {0,2}

theorem provider_earlier : ∀ i j : Fin 4, j ∈ providerParents i → j.val < i.val := by
  decide

def providerConclusion (i : Fin 4) (p : FiniteProviderPayload ns nx na) : Prop :=
  if i = 0 then MatricesBound p
  else if i = 1 then SurvivalGuarantee p
  else if i = 2 then SurvivalGuarantee p ∧ CQ1Guarantee p
  else (SurvivalGuarantee p ∧ CQ1Guarantee p) ∧ TransportGuarantee p

def providerExternal (p : FiniteProviderPayload ns nx na) (i : Fin 4) : Prop :=
  if i = 2 then originalAdmissible p.subject
  else if i = 3 then approximateAdmissible p.subject else True

def providerReceiptValid (p : FiniteProviderPayload ns nx na) (i : Fin 4) : Prop :=
  if i = 0 then MatrixChecks p else if i = 1 then SurvivalChecks p
  else if i = 2 then CQ1ReceiptValid p else TransportReceiptValid p

theorem provider_local_sound (p : FiniteProviderPayload ns nx na) (i : Fin 4)
    (he : providerExternal p i) (hr : providerReceiptValid p i)
    (hp : ∀ j, j ∈ providerParents i → providerConclusion j p) :
    providerConclusion i p := by
  fin_cases i
  · exact checked_matrices p hr
  · have hb : MatricesBound p := hp 0 (by decide)
    exact checked_survival_pair p hb hr
  · have hb : MatricesBound p := hp 0 (by decide)
    have hs : SurvivalGuarantee p := hp 1 (by decide)
    exact ⟨hs, checked_cq1_binding p hb he hr⟩
  · have hb : MatricesBound p := hp 0 (by decide)
    have hc : SurvivalGuarantee p ∧ CQ1Guarantee p := hp 2 (by decide)
    exact ⟨hc, checked_transport_binding p hb hc.2 he hr⟩

def providerJudgement (p : FiniteProviderPayload ns nx na) (i : Fin 4) :
    Judgement (FiniteProviderPayload ns nx na) :=
  ⟨p,providerConclusion i⟩

def finiteProviderPipeline (p : FiniteProviderPayload ns nx na) :
    Pipeline (FiniteProviderPayload ns nx na) 4 where
  conclusions := providerJudgement p
  parents := providerParents
  earlier := provider_earlier
  required := fun _ j => providerJudgement p j
  bridges := fun _ j _ => identity_transport (providerJudgement p j)
  external := providerExternal p
  receiptValid := providerReceiptValid p
  localSound := provider_local_sound p

theorem finite_provider_pipeline_sound (p : FiniteProviderPayload ns nx na)
    (he : ∀ i, providerExternal p i) (hr : ∀ i, providerReceiptValid p i) :
    ∀ i, providerConclusion i p :=
  pipeline_sound (finiteProviderPipeline p) he hr

theorem finite_provider_final (p : FiniteProviderPayload ns nx na)
    (he : ∀ i, providerExternal p i) (hr : ∀ i, providerReceiptValid p i) :
    (SurvivalGuarantee p ∧ CQ1Guarantee p) ∧ TransportGuarantee p :=
  finite_provider_pipeline_sound p he hr 3

end PermanssonResearch.Composition
