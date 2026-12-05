import PermanssonResearch.Composition.ExactQuotientBinding

/-! Exact finite induced-law property and margin transport. Equality of an
effect image survives a many-to-one comparison map; a coarse CQ-1
certificate does not follow without its own comparison nontriviality. -/
namespace PermanssonResearch.Composition

open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt
open PermanssonResearch.ApplicationBridge.QuotientReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false

variable {n m ns nx na ms mx : ℕ}

/-- Reuse the existing lumped exit recursion, not a new quotient solver. -/
theorem lumped_survival (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (h : Lumpable K C q)
    (Q : Finset (Fin n)) (Qc : Finset (Fin m)) (hQ : Q = liftRegion q Qc)
    (t : ℕ) (y : Fin n) :
    FiniteScoreReceipt.survival K Q t y = FiniteScoreReceipt.survival C Qc t (q y) := by
  rw [hQ]
  unfold FiniteScoreReceipt.survival
  rw [lumped_exit_value K C q h Qc t y]

theorem lumped_prefix_value (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (h : Lumpable K C q)
    (Q : Finset (Fin n)) (Qc : Finset (Fin m)) (hQ : Q = liftRegion q Qc)
    (t : ℕ) (y : Fin n) :
    boundPrefixValue K Q t y = boundPrefixValue C Qc t (q y) := by
  unfold boundPrefixValue
  rw [baseline_value, baseline_value, lumped_survival K C q h Q Qc hQ t y]

theorem checked_coarse_value (K : RationalMarkovMatrix n) (Q : Finset (Fin n))
    (L : ℕ) (table : ℕ → Fin n → ℚ) (h : checkSurvivalTable K Q L table = true)
    (t : ℕ) (ht : t ≤ L) (y : Fin n) :
    boundPrefixValue K Q t y = (table t y : ℝ) := by
  unfold checkSurvivalTable at h
  have he : SurvivalTableChecks K Q L table := of_decide_eq_true h
  have hv : table t y = FiniteScoreReceipt.survival K Q t y :=
    he ⟨t, Nat.lt_succ_of_le ht⟩ y
  unfold boundPrefixValue
  rw [baseline_value, hv]

theorem effect_image_eq (B : Finset (Fin n)) (q : Fin n → Fin m)
    (f : Fin n → ℚ) (g : Fin m → ℚ) (h : ∀ y ∈ B, f y = g (q y)) :
    B.image f = (B.image q).image g := by
  ext v
  constructor
  · intro hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨q y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, (h y hy).symm⟩
  · intro hv
    obtain ⟨c, hc, hcval⟩ := Finset.mem_image.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image.mpr ⟨y, hy, (h y hy).trans hcval⟩

theorem finite_margin_witness_transport (B : Finset (Fin n)) (q : Fin n → Fin m)
    (f : Fin n → ℚ) (g : Fin m → ℚ) (k : ℚ)
    (h : ∀ y ∈ B, f y = g (q y)) (hf : FiniteMarginWitness B f k) :
    FiniteMarginWitness (B.image q) g k := by
  obtain ⟨hlo, x, hx, hatt⟩ := hf
  constructor
  · intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    rw [← h y hy]
    exact hlo y hy
  · exact ⟨q x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, (h x hx).symm.trans hatt⟩

theorem finite_margin_witness_unique (B : Finset (Fin n)) (f : Fin n → ℚ)
    {k l : ℚ} (hk : FiniteMarginWitness B f k) (hl : FiniteMarginWitness B f l) : k = l := by
  obtain ⟨hklo, y, hy, hyval⟩ := hk
  obtain ⟨hllo, z, hz, hzval⟩ := hl
  have hkl := hklo z hz
  have hlk := hllo y hy
  rw [hzval] at hkl
  rw [hyval] at hlk
  exact le_antisymm hkl hlk

def RoleTransport (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (R Q : Finset (Fin n)) (Rc Qc : Finset (Fin m)) : Prop :=
  (∀ t y, boundPrefixValue K R t y = boundPrefixValue C Rc t (q y)) ∧
  (∀ t y, boundPrefixValue K Q t y = boundPrefixValue C Qc t (q y))

theorem checked_role_transport (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (hl : Lumpable K C q) (R Q : Finset (Fin n))
    (Rc Qc : Finset (Fin m)) (hR : R = liftRegion q Rc) (hQ : Q = liftRegion q Qc) :
    RoleTransport K C q R Q Rc Qc :=
  ⟨lumped_prefix_value K C q hl R Rc hR, lumped_prefix_value K C q hl Q Qc hQ⟩

def CoarseTableGuarantee (d : ExactQuotientData ns nx ms mx)
    (Q : Finset (Fin (ms * mx))) (L : ℕ) (tables : PrefixBudgetTables (ms * mx)) : Prop :=
  ∀ t, t ≤ L → ∀ y,
    boundPrefixValue d.K0 Q t y = (tables.originalBase t y : ℝ) ∧
    boundPrefixValue d.K1 Q t y = (tables.originalTreated t y : ℝ) ∧
    boundPrefixValue d.A0 Q t y = (tables.approximateBase t y : ℝ) ∧
    boundPrefixValue d.A1 Q t y = (tables.approximateTreated t y : ℝ)

theorem checked_coarse_tables (d : ExactQuotientData ns nx ms mx)
    (Q : Finset (Fin (ms * mx))) (L : ℕ) (tables : PrefixBudgetTables (ms * mx))
    (h : CoarseTableChecks d Q L tables) : CoarseTableGuarantee d Q L tables := by
  intro t ht y
  exact ⟨checked_coarse_value _ _ _ _ h.1 t ht y,
    checked_coarse_value _ _ _ _ h.2.1 t ht y,
    checked_coarse_value _ _ _ _ h.2.2.1 t ht y,
    checked_coarse_value _ _ _ _ h.2.2.2 t ht y⟩

def PairMarginGuarantee (B : Finset (Fin n)) (Bc : Finset (Fin m))
    (f : Fin n → ℚ) (g : Fin m → ℚ) (k : ℚ) : Prop :=
  FiniteMarginWitness B f k ∧ FiniteMarginWitness Bc g k ∧ B.image f = Bc.image g

theorem checked_pair_margin (K J : RationalMarkovMatrix n) (C D : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (hK : Lumpable K C q) (hJ : Lumpable J D q)
    (Q B : Finset (Fin n)) (Qc Bc : Finset (Fin m))
    (hQ : Q = liftRegion q Qc) (hB : Bc = B.image q) (L : ℕ) (k : ℚ)
    (hf : FiniteMarginWitness B (finiteEffect K J Q L) k) :
    PairMarginGuarantee B Bc (finiteEffect K J Q L) (finiteEffect C D Qc L) k := by
  have he : ∀ y ∈ B, finiteEffect K J Q L y = finiteEffect C D Qc L (q y) := by
    intro y _
    unfold finiteEffect
    rw [lumped_survival K C q hK Q Qc hQ L y, lumped_survival J D q hJ Q Qc hQ L y]
  rw [hB]
  exact ⟨hf, finite_margin_witness_transport B q _ _ k he hf, effect_image_eq B q _ _ he⟩

def CoarseBudgetGuarantee (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) : Prop :=
  ∀ c ∈ d.comparison,
    |boundPrefixValue d.K0 d.propertySet p.subject.horizon c -
      boundPrefixValue d.A0 d.propertySet p.subject.horizon c| ≤
      (env p.receipt.delta0 p.subject.horizon : ℝ) ∧
    |boundPrefixValue d.K1 d.propertySet p.subject.horizon c -
      boundPrefixValue d.A1 d.propertySet p.subject.horizon c| ≤
      (env p.receipt.deltaJ p.subject.horizon : ℝ)

structure QuotientGuarantee (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) : Prop where
  geometry : QuotientGeometryChecks p d
  originalBase : RoleTransport (inducedMatrix p.subject.base) d.K0 d.projection
    p.subject.region p.subject.propertySet d.region d.propertySet
  originalTreated : RoleTransport (inducedMatrix p.subject.treated) d.K1 d.projection
    p.subject.region p.subject.propertySet d.region d.propertySet
  approximateBase : RoleTransport (inducedMatrix p.subject.approxBase) d.A0 d.projection
    p.subject.region p.subject.propertySet d.region d.propertySet
  approximateTreated : RoleTransport (inducedMatrix p.subject.approxTreated) d.A1 d.projection
    p.subject.region p.subject.propertySet d.region d.propertySet
  regionTables : CoarseTableGuarantee d d.region p.subject.horizon d.regionTables
  propertyTables : CoarseTableGuarantee d d.propertySet p.subject.horizon d.propertyTables
  originalMargin : PairMarginGuarantee p.subject.comparison d.comparison
    (finiteEffect (inducedMatrix p.subject.base) (inducedMatrix p.subject.treated)
      p.subject.propertySet p.subject.horizon)
    (finiteEffect d.K0 d.K1 d.propertySet p.subject.horizon) d.originalMargin
  approximateMargin : PairMarginGuarantee p.subject.comparison d.comparison
    (finiteEffect (inducedMatrix p.subject.approxBase) (inducedMatrix p.subject.approxTreated)
      p.subject.propertySet p.subject.horizon)
    (finiteEffect d.A0 d.A1 d.propertySet p.subject.horizon) d.approximateMargin
  originalMarginBound : d.originalMargin = p.subject.kappa
  retainedLowerBound : p.subject.kappa - env p.receipt.delta0 p.subject.horizon -
    env p.receipt.deltaJ p.subject.horizon ≤ d.approximateMargin
  budgets : CoarseBudgetGuarantee p d

theorem checked_quotient_guarantee (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) (hb : MatricesBound p)
    (hbud : PropertyBudgetGuarantee p) (h : checkExactQuotient p d = true) :
    QuotientGuarantee p d := by
  obtain ⟨hg, hl, hr, hq, hm⟩ := checkExactQuotient_sound p d h
  have hg' := hg
  obtain ⟨_, _, _, hR, hQ, _, hB⟩ := hg'
  obtain ⟨h0, h1, ha0, ha1⟩ := checked_actual_lumpability p d hb hl
  unfold FineMarginChecks at hm
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at hm
  obtain ⟨hm0, hmA, hk, hlow⟩ := hm
  have g0 := checked_role_transport _ _ _ h0 _ _ _ _ hR hQ
  have g1 := checked_role_transport _ _ _ h1 _ _ _ _ hR hQ
  have ga0 := checked_role_transport _ _ _ ha0 _ _ _ _ hR hQ
  have ga1 := checked_role_transport _ _ _ ha1 _ _ _ _ hR hQ
  refine ⟨hg, g0, g1, ga0, ga1, checked_coarse_tables _ _ _ _ hr,
    checked_coarse_tables _ _ _ _ hq, checked_pair_margin _ _ _ _ _ h0 h1 _ _ _ _ hQ hB _ _ hm0,
    checked_pair_margin _ _ _ _ _ ha0 ha1 _ _ _ _ hQ hB _ _ hmA, hk, hlow, ?_⟩
  intro c hc
  rw [hB] at hc
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hb0, hbJ⟩ := hbud y hy
  rw [intervened_prefix_value, intervened_prefix_value] at hbJ
  constructor
  · rw [← g0.2 p.subject.horizon y, ← ga0.2 p.subject.horizon y]
    exact hb0
  · rw [← g1.2 p.subject.horizon y, ← ga1.2 p.subject.horizon y]
    exact hbJ

def ComposedR4Guarantee (p : FiniteProviderPayload ns nx na)
    (t : PrefixBudgetTables (ns * nx)) (d : ExactQuotientData ns nx ms mx) : Prop :=
  (((SurvivalGuarantee p ∧ CQ1Guarantee p) ∧ TransportGuarantee p) ∧
    (PropertyTableGuarantee p t ∧ PropertyBudgetGuarantee p)) ∧ QuotientGuarantee p d

theorem quotient_after_pipeline (p : FiniteProviderPayload ns nx na)
    (t : PrefixBudgetTables (ns * nx)) (d : ExactQuotientData ns nx ms mx)
    (he : ∀ i, providerExternal p i) (hr : ∀ i, providerReceiptValid p i)
    (hc : checkPropertyTables p t = true) (hq : checkExactQuotient p d = true) :
    ComposedR4Guarantee p t d := by
  have upstream := property_budget_after_pipeline p t he hr hc
  have hb : MatricesBound p := finite_provider_pipeline_sound p he hr 0
  exact ⟨upstream, checked_quotient_guarantee p d hb upstream.2.2 hq⟩

end PermanssonResearch.Composition
