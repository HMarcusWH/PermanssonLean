import PermanssonResearch.Composition.FiniteProviderPipeline

/-! A-01c1 / R3: a checked TV budget for the actual finite prefix property.
The region of persistence is not the property set. All four property tables
are checked on the actual bound induced matrices; the original comparison
domain and observation horizon remain unchanged. Baseline and intervention
budgets remain separate. This is not a metric/W1 conversion or a long-run
or external identification theorem. -/
namespace PermanssonResearch.Composition

open MeasureTheory ProbabilityTheory
open PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ApplicationBridge.QuantitativeReceipt
open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt
open PermanssonResearch.ReverseSolver
open PermanssonResearch.ReverseSolver.FiniteStrategicRealization
open PermanssonResearch.ConstitutiveQuasi
set_option autoImplicit false
attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov

variable {ns nx na n : ℕ}

structure PrefixBudgetTables (n : ℕ) where
  originalBase : ℕ → Fin n → ℚ
  originalTreated : ℕ → Fin n → ℚ
  approximateBase : ℕ → Fin n → ℚ
  approximateTreated : ℕ → Fin n → ℚ

def PropertyTableChecks (p : FiniteProviderPayload ns nx na)
    (t : PrefixBudgetTables (ns * nx)) : Prop :=
  checkSurvivalTable p.receipt.K0 p.subject.propertySet p.subject.horizon t.originalBase = true ∧
  checkSurvivalTable p.receipt.K1 p.subject.propertySet p.subject.horizon t.originalTreated = true ∧
  checkSurvivalTable p.receipt.A0 p.subject.propertySet p.subject.horizon t.approximateBase = true ∧
  checkSurvivalTable p.receipt.A1 p.subject.propertySet p.subject.horizon t.approximateTreated = true

instance (p : FiniteProviderPayload ns nx na) (t : PrefixBudgetTables (ns * nx)) :
    Decidable (PropertyTableChecks p t) := by
  unfold PropertyTableChecks
  infer_instance

def checkPropertyTables (p : FiniteProviderPayload ns nx na)
    (t : PrefixBudgetTables (ns * nx)) : Bool :=
  decide (PropertyTableChecks p t)

theorem checkPropertyTables_sound (p : FiniteProviderPayload ns nx na)
    (t : PrefixBudgetTables (ns * nx)) (h : checkPropertyTables p t = true) :
    PropertyTableChecks p t := by
  unfold checkPropertyTables at h
  exact of_decide_eq_true h

/-- The actual [0,1] prefix-score expectation of the realized matrix. -/
noncomputable def boundPrefixValue (K : RationalMarkovMatrix n)
    (Q : Finset (Fin n)) (L : ℕ) (y : Fin n) : ℝ :=
  baselinePropertyValue ((prefixScore Q L).toRegimeProperty L) (realizedModel K) (decode y)

theorem intervened_prefix_value (K J : RationalMarkovMatrix n)
    (Q : Finset (Fin n)) (L : ℕ) (y : Fin n) :
    intervenedPropertyValue ((prefixScore Q L).toRegimeProperty L)
      (rationalStrategicIntervention K J).intervention (decode y) =
      boundPrefixValue J Q L y := by
  unfold boundPrefixValue
  rw [intervened_value, baseline_value]

/-- Row TV transfers to this bounded measurable score by the existing
common-prefix-mass theorem, not an arbitrary score/metric conversion. -/
theorem prefix_property_tv_bound (K A : RationalMarkovMatrix n)
    (Q : Finset (Fin n)) (L : ℕ) (y : Fin n) (δ : ℚ)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hrow : ∀ i, rowTV K A i ≤ δ) :
    |boundPrefixValue K Q L y - boundPrefixValue A Q L y| ≤ (env δ L : ℝ) := by
  have ht := finitePathExpectation_abs_le_geometric
    (realizedModel K).inducedKernel (realizedModel A).inducedKernel
    (by exact_mod_cast h0) (by exact_mod_cast h1)
    (realized_uniformTV K A δ hrow) (decode y) L (prefixScore Q L)
  rw [geometricTVEnvelope_cast] at ht
  unfold boundPrefixValue
  rw [← finitePathExpectation_eq_baselineProperty (realizedModel K) (decode y) L (prefixScore Q L),
    ← finitePathExpectation_eq_baselineProperty (realizedModel A) (decode y) L (prefixScore Q L)]
  exact ht

def PropertyTableGuarantee (p : FiniteProviderPayload ns nx na)
    (tables : PrefixBudgetTables (ns * nx)) : Prop :=
  ∀ t, t ≤ p.subject.horizon → ∀ y,
    boundPrefixValue (inducedMatrix p.subject.base) p.subject.propertySet t y =
      (tables.originalBase t y : ℝ) ∧
    boundPrefixValue (inducedMatrix p.subject.treated) p.subject.propertySet t y =
      (tables.originalTreated t y : ℝ) ∧
    boundPrefixValue (inducedMatrix p.subject.approxBase) p.subject.propertySet t y =
      (tables.approximateBase t y : ℝ) ∧
    boundPrefixValue (inducedMatrix p.subject.approxTreated) p.subject.propertySet t y =
      (tables.approximateTreated t y : ℝ)

theorem checked_property_tables (p : FiniteProviderPayload ns nx na)
    (tables : PrefixBudgetTables (ns * nx)) (hb : MatricesBound p)
    (hc : checkPropertyTables p tables = true) : PropertyTableGuarantee p tables := by
  have h := checkPropertyTables_sound p tables hc
  unfold PropertyTableGuarantee boundPrefixValue
  intro t ht y
  exact ⟨checked_bound_prefix _ _ _ _ _ hb.1 h.1 t ht y,
    checked_bound_prefix _ _ _ _ _ hb.2.1 h.2.1 t ht y,
    checked_bound_prefix _ _ _ _ _ hb.2.2.1 h.2.2.1 t ht y,
    checked_bound_prefix _ _ _ _ _ hb.2.2.2 h.2.2.2 t ht y⟩

def PropertyBudgetGuarantee (p : FiniteProviderPayload ns nx na) : Prop :=
  ∀ y ∈ p.subject.comparison,
    |boundPrefixValue (inducedMatrix p.subject.base) p.subject.propertySet p.subject.horizon y -
      boundPrefixValue (inducedMatrix p.subject.approxBase) p.subject.propertySet p.subject.horizon y| ≤
      (env p.receipt.delta0 p.subject.horizon : ℝ) ∧
    |intervenedPropertyValue ((prefixScore p.subject.propertySet p.subject.horizon).toRegimeProperty p.subject.horizon)
        (rationalStrategicIntervention (inducedMatrix p.subject.base) (inducedMatrix p.subject.treated)).intervention (decode y) -
      intervenedPropertyValue ((prefixScore p.subject.propertySet p.subject.horizon).toRegimeProperty p.subject.horizon)
        (rationalStrategicIntervention (inducedMatrix p.subject.approxBase) (inducedMatrix p.subject.approxTreated)).intervention (decode y)| ≤
      (env p.receipt.deltaJ p.subject.horizon : ℝ)

/-- The original comparison domain is retained, and the two role-specific
bounds use the actual preceding matrix/transport receipt predicates. -/
theorem checked_property_budgets (p : FiniteProviderPayload ns nx na)
    (hb : MatricesBound p) (ht : TransportReceiptValid p) :
    PropertyBudgetGuarantee p := by
  unfold TransportReceiptValid at ht
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at ht
  obtain ⟨h0, h01, hJ, hJ1, hr0, hrJ, _⟩ := checkTransport_sound _ _ _ _ _ _ _ _ ht
  intro y _
  constructor
  · exact prefix_property_tv_bound _ _ _ _ y _ h0 h01 hr0
  · rw [intervened_prefix_value, intervened_prefix_value]
    exact prefix_property_tv_bound _ _ _ _ y _ hJ hJ1 hrJ

/-- R3 consumes the proved output of the existing R1/R2 pipeline. It cannot
replace that pipeline's receipt conditions with a numeric status. -/
theorem property_budget_after_pipeline (p : FiniteProviderPayload ns nx na)
    (tables : PrefixBudgetTables (ns * nx))
    (he : ∀ i, providerExternal p i) (hr : ∀ i, providerReceiptValid p i)
    (hc : checkPropertyTables p tables = true) :
    ((SurvivalGuarantee p ∧ CQ1Guarantee p) ∧ TransportGuarantee p) ∧
      (PropertyTableGuarantee p tables ∧ PropertyBudgetGuarantee p) := by
  have hb : MatricesBound p := finite_provider_pipeline_sound p he hr 0
  exact ⟨finite_provider_final p he hr,
    checked_property_tables p tables hb hc, checked_property_budgets p hb (hr 3)⟩

end PermanssonResearch.Composition
