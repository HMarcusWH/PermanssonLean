import PermanssonResearch.Composition.ApproxQuotientBinding

/-! R4c: four-role approximate quotient composition from R3.
The existing ExactQuotientData is only a geometry/table carrier here.
No exact lumpability, exact GR/PR, or coarse CQ-1 is inferred. -/
namespace PermanssonResearch.Composition

open MeasureTheory ProbabilityTheory
open PermanssonLean PermanssonLean.ProbabilitySupport PermanssonLean.RegimeSpecification
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt
open PermanssonResearch.ApplicationBridge.QuotientReceipt
open PermanssonResearch.ReverseSolver
open PermanssonResearch.ReverseSolver.FiniteStrategicRealization
open PermanssonResearch.Quotient
open PermanssonResearch.ConstitutiveQuasi
set_option autoImplicit false
attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov

variable {n m ns nx na ms mx : ℕ}

structure ApproxQuotientData (ns nx ms mx : ℕ) where
  geometry : ExactQuotientData ns nx ms mx
  defect0 : ℚ
  defectJ : ℚ
  defectA0 : ℚ
  defectAJ : ℚ
  coarseOriginalMargin : ℚ
  coarseApproximateMargin : ℚ

def FourApproxRoles (p : FiniteProviderPayload ns nx na)
    (d : ApproxQuotientData ns nx ms mx) : Prop :=
  checkApproxRole p.receipt.K0 d.geometry.K0 d.geometry.projection d.defect0 = true ∧
  checkApproxRole p.receipt.K1 d.geometry.K1 d.geometry.projection d.defectJ = true ∧
  checkApproxRole p.receipt.A0 d.geometry.A0 d.geometry.projection d.defectA0 = true ∧
  checkApproxRole p.receipt.A1 d.geometry.A1 d.geometry.projection d.defectAJ = true

instance (p : FiniteProviderPayload ns nx na) (d : ApproxQuotientData ns nx ms mx) :
    Decidable (FourApproxRoles p d) := by
  unfold FourApproxRoles
  infer_instance

def CoarseApproxMinima (p : FiniteProviderPayload ns nx na)
    (d : ApproxQuotientData ns nx ms mx) : Prop :=
  FiniteMarginWitness d.geometry.comparison
    (finiteEffect d.geometry.K0 d.geometry.K1 d.geometry.propertySet p.subject.horizon)
    d.coarseOriginalMargin ∧
  FiniteMarginWitness d.geometry.comparison
    (finiteEffect d.geometry.A0 d.geometry.A1 d.geometry.propertySet p.subject.horizon)
    d.coarseApproximateMargin

instance (p : FiniteProviderPayload ns nx na) (d : ApproxQuotientData ns nx ms mx) :
    Decidable (CoarseApproxMinima p d) := by
  unfold CoarseApproxMinima
  infer_instance

def ApproxCompositionChecks (p : FiniteProviderPayload ns nx na)
    (d : ApproxQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na) : Prop :=
  QuotientGeometryChecks p d.geometry ∧
  CoarseSourceMatrixChecks d.geometry w ∧
  FourApproxRoles p d ∧
  CoarseTableChecks d.geometry d.geometry.region p.subject.horizon d.geometry.regionTables ∧
  CoarseTableChecks d.geometry d.geometry.propertySet p.subject.horizon d.geometry.propertyTables ∧
  FineMarginChecks p d.geometry ∧ CoarseApproxMinima p d ∧
  w.firstStart ∈ d.geometry.comparison ∧ w.secondStart ∈ d.geometry.comparison ∧
  w.firstStart ≠ w.secondStart

instance (p : FiniteProviderPayload ns nx na) (d : ApproxQuotientData ns nx ms mx)
    (w : CoarseCQ1Inputs ms mx na) : Decidable (ApproxCompositionChecks p d w) := by
  unfold ApproxCompositionChecks
  infer_instance

def checkApproxComposition (p : FiniteProviderPayload ns nx na)
    (d : ApproxQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na) : Bool :=
  decide (ApproxCompositionChecks p d w)

theorem checkApproxComposition_sound (p : FiniteProviderPayload ns nx na)
    (d : ApproxQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na)
    (h : checkApproxComposition p d w = true) : ApproxCompositionChecks p d w := by
  unfold checkApproxComposition at h
  exact of_decide_eq_true h

def ApproxRoleGuarantee (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (R Q : Finset (Fin n)) (Rc Qc : Finset (Fin m)) (δ : ℚ) : Prop :=
  (∀ t y, |boundPrefixValue K R t y - boundPrefixValue C Rc t (q y)| ≤ (env δ t : ℝ)) ∧
  (∀ t y, |boundPrefixValue K Q t y - boundPrefixValue C Qc t (q y)| ≤ (env δ t : ℝ))

theorem checked_approx_role_guarantee (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (R Q : Finset (Fin n)) (Rc Qc : Finset (Fin m)) (δ : ℚ)
    (h : checkApproxRole K C q δ = true)
    (hR : R = liftRegion q Rc) (hQ : Q = liftRegion q Qc) :
    ApproxRoleGuarantee K C q R Q Rc Qc δ := by
  constructor
  · intro t y
    rw [hR]
    exact checked_projected_property_bound K C q δ h Rc y t
  · intro t y
    rw [hQ]
    exact checked_projected_property_bound K C q δ h Qc y t

/-- Both minima are attained and the coarse domain is the complete image.
No injectivity or equality of fine/coarse effect images is needed. -/
theorem finite_minimum_abs_le (B : Finset (Fin n)) (Bc : Finset (Fin m))
    (q : Fin n → Fin m) (f : Fin n → ℚ) (g : Fin m → ℚ) (a b e : ℚ)
    (hB : Bc = B.image q) (hf : FiniteMarginWitness B f a)
    (hg : FiniteMarginWitness Bc g b) (h : ∀ y ∈ B, |f y - g (q y)| ≤ e) :
    |a - b| ≤ e := by
  obtain ⟨hfl, x, hx, hfx⟩ := hf
  obtain ⟨hgl, c, hc, hgc⟩ := hg
  have hcx : q x ∈ Bc := by
    rw [hB]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hc' : c ∈ B.image q := by rw [← hB]; exact hc
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc'
  have hx' := abs_le.mp (h x hx)
  have hy' := abs_le.mp (h y hy)
  have hxg := hgl (q x) hcx
  have hyf := hfl y hy
  rw [hfx] at hx'
  rw [hgc] at hy'
  exact abs_le.mpr ⟨by linarith [hx'.1], by linarith [hy'.2]⟩

theorem finite_effect_approx_bound (K J : RationalMarkovMatrix n)
    (C D : RationalMarkovMatrix m) (q : Fin n → Fin m)
    (Q : Finset (Fin n)) (Qc : Finset (Fin m)) (L : ℕ) (y : Fin n)
    (e0 eJ : ℚ)
    (h0 : |boundPrefixValue K Q L y - boundPrefixValue C Qc L (q y)| ≤ (e0 : ℝ))
    (hJ : |boundPrefixValue J Q L y - boundPrefixValue D Qc L (q y)| ≤ (eJ : ℝ)) :
    |finiteEffect K J Q L y - finiteEffect C D Qc L (q y)| ≤ e0 + eJ := by
  have h := abs_dist_sub_dist_le (boundPrefixValue K Q L y) (boundPrefixValue J Q L y)
    (boundPrefixValue C Qc L (q y)) (boundPrefixValue D Qc L (q y))
  simp only [Real.dist_eq] at h
  have hh := h.trans (add_le_add h0 hJ)
  simp only [boundPrefixValue, baseline_value] at hh
  unfold finiteEffect
  exact_mod_cast hh

structure ApproxPairGuarantee (B : Finset (Fin n)) (Bc : Finset (Fin m))
    (q : Fin n → Fin m) (f : Fin n → ℚ) (g : Fin m → ℚ) (a b e : ℚ) : Prop where
  fineMinimum : FiniteMarginWitness B f a
  coarseMinimum : FiniteMarginWitness Bc g b
  pointwise : ∀ y ∈ B, |f y - g (q y)| ≤ e
  marginBudget : |a - b| ≤ e

theorem checked_approx_pair (K J : RationalMarkovMatrix n) (C D : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (R Q B : Finset (Fin n)) (Rc Qc Bc : Finset (Fin m))
    (L : ℕ) (δ0 δJ a b : ℚ)
    (h0 : ApproxRoleGuarantee K C q R Q Rc Qc δ0)
    (hJ : ApproxRoleGuarantee J D q R Q Rc Qc δJ)
    (hB : Bc = B.image q)
    (hf : FiniteMarginWitness B (finiteEffect K J Q L) a)
    (hg : FiniteMarginWitness Bc (finiteEffect C D Qc L) b) :
    ApproxPairGuarantee B Bc q (finiteEffect K J Q L) (finiteEffect C D Qc L)
      a b (env δ0 L + env δJ L) := by
  have h : ∀ y ∈ B, |finiteEffect K J Q L y - finiteEffect C D Qc L (q y)| ≤
      env δ0 L + env δJ L := by
    intro y _
    exact finite_effect_approx_bound K J C D q Q Qc L y _ _ (h0.2 L y) (hJ.2 L y)
  exact ⟨hf, hg, h, finite_minimum_abs_le B Bc q _ _ a b _ hB hf hg h⟩

theorem prefix_value_diff_le_one (K J : RationalMarkovMatrix n) (Q : Finset (Fin n))
    (L : ℕ) (y : Fin n) : |boundPrefixValue K Q L y - boundPrefixValue J Q L y| ≤ 1 := by
  rw [← prefixLaw_real_value K Q y L, ← prefixLaw_real_value J Q y L]
  let μ := finitePrefixLaw (realizedModel K).inducedKernel (decode y) L
  let ν := finitePrefixLaw (realizedModel J).inducedKernel (decode y) L
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  change |μ.real (prefixSet Q L) - ν.real (prefixSet Q L)| ≤ 1
  have ha : 0 ≤ μ.real (prefixSet Q L) := measureReal_nonneg
  have hb : 0 ≤ ν.real (prefixSet Q L) := measureReal_nonneg
  have hc : μ.real (prefixSet Q L) ≤ 1 := measureReal_le_one
  have hd : ν.real (prefixSet Q L) ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> linarith

def ApproxCrossBudgets (p : FiniteProviderPayload ns nx na)
    (d : ApproxQuotientData ns nx ms mx) : Prop :=
  ∀ c ∈ d.geometry.comparison,
    |boundPrefixValue d.geometry.K0 d.geometry.propertySet p.subject.horizon c -
      boundPrefixValue d.geometry.A0 d.geometry.propertySet p.subject.horizon c| ≤
      min 1 ((env d.defect0 p.subject.horizon : ℝ) +
        (env p.receipt.delta0 p.subject.horizon : ℝ) + (env d.defectA0 p.subject.horizon : ℝ)) ∧
    |boundPrefixValue d.geometry.K1 d.geometry.propertySet p.subject.horizon c -
      boundPrefixValue d.geometry.A1 d.geometry.propertySet p.subject.horizon c| ≤
      min 1 ((env d.defectJ p.subject.horizon : ℝ) +
        (env p.receipt.deltaJ p.subject.horizon : ℝ) + (env d.defectAJ p.subject.horizon : ℝ))

structure ApproxQuotientGuarantee (p : FiniteProviderPayload ns nx na)
    (d : ApproxQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na) : Prop where
  geometry : QuotientGeometryChecks p d.geometry
  sourceAdmissible : CoarseSourceAdmissible p w
  sourceBound : CoarseSourceBound d.geometry w
  distinctStarts : w.firstStart ∈ d.geometry.comparison ∧
    w.secondStart ∈ d.geometry.comparison ∧ w.firstStart ≠ w.secondStart
  originalBase : ApproxRoleGuarantee (inducedMatrix p.subject.base) d.geometry.K0 d.geometry.projection
    p.subject.region p.subject.propertySet d.geometry.region d.geometry.propertySet d.defect0
  originalTreated : ApproxRoleGuarantee (inducedMatrix p.subject.treated) d.geometry.K1 d.geometry.projection
    p.subject.region p.subject.propertySet d.geometry.region d.geometry.propertySet d.defectJ
  approximateBase : ApproxRoleGuarantee (inducedMatrix p.subject.approxBase) d.geometry.A0 d.geometry.projection
    p.subject.region p.subject.propertySet d.geometry.region d.geometry.propertySet d.defectA0
  approximateTreated : ApproxRoleGuarantee (inducedMatrix p.subject.approxTreated) d.geometry.A1 d.geometry.projection
    p.subject.region p.subject.propertySet d.geometry.region d.geometry.propertySet d.defectAJ
  regionTables : CoarseTableGuarantee d.geometry d.geometry.region p.subject.horizon d.geometry.regionTables
  propertyTables : CoarseTableGuarantee d.geometry d.geometry.propertySet p.subject.horizon d.geometry.propertyTables
  originalMargin : ApproxPairGuarantee p.subject.comparison d.geometry.comparison d.geometry.projection
    (finiteEffect (inducedMatrix p.subject.base) (inducedMatrix p.subject.treated) p.subject.propertySet p.subject.horizon)
    (finiteEffect d.geometry.K0 d.geometry.K1 d.geometry.propertySet p.subject.horizon)
    d.geometry.originalMargin d.coarseOriginalMargin (env d.defect0 p.subject.horizon + env d.defectJ p.subject.horizon)
  approximateMargin : ApproxPairGuarantee p.subject.comparison d.geometry.comparison d.geometry.projection
    (finiteEffect (inducedMatrix p.subject.approxBase) (inducedMatrix p.subject.approxTreated) p.subject.propertySet p.subject.horizon)
    (finiteEffect d.geometry.A0 d.geometry.A1 d.geometry.propertySet p.subject.horizon)
    d.geometry.approximateMargin d.coarseApproximateMargin (env d.defectA0 p.subject.horizon + env d.defectAJ p.subject.horizon)
  originalMarginBound : d.geometry.originalMargin = p.subject.kappa
  retainedFineLowerBound : p.subject.kappa - env p.receipt.delta0 p.subject.horizon -
    env p.receipt.deltaJ p.subject.horizon ≤ d.geometry.approximateMargin
  retainedCoarseLowerBound : max 0 (p.subject.kappa - env p.receipt.delta0 p.subject.horizon -
    env p.receipt.deltaJ p.subject.horizon - env d.defectA0 p.subject.horizon -
    env d.defectAJ p.subject.horizon) ≤ d.coarseApproximateMargin
  crossBudgets : ApproxCrossBudgets p d

theorem checked_approx_composition (p : FiniteProviderPayload ns nx na)
    (d : ApproxQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na)
    (hb : MatricesBound p) (hbud : PropertyBudgetGuarantee p)
    (ha : CoarseSourceAdmissible p w) (h : checkApproxComposition p d w = true) :
    ApproxQuotientGuarantee p d w := by
  obtain ⟨hg, hs, hd, htR, htQ, hm, hc, hy, hz, hne⟩ := checkApproxComposition_sound p d w h
  have hw := checked_coarse_source_matrices d.geometry w hs
  have hg' := hg
  obtain ⟨_, _, _, hR, hQ, _, hB⟩ := hg'
  unfold FourApproxRoles at hd
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at hd
  obtain ⟨hd0, hdJ, hdA0, hdAJ⟩ := hd
  unfold FineMarginChecks at hm
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at hm
  obtain ⟨hf0, hfA, hk, hl⟩ := hm
  have g0 := checked_approx_role_guarantee _ _ _ _ _ _ _ _ hd0 hR hQ
  have gJ := checked_approx_role_guarantee _ _ _ _ _ _ _ _ hdJ hR hQ
  have gA0 := checked_approx_role_guarantee _ _ _ _ _ _ _ _ hdA0 hR hQ
  have gAJ := checked_approx_role_guarantee _ _ _ _ _ _ _ _ hdAJ hR hQ
  have m0 := checked_approx_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g0 gJ hB hf0 hc.1
  have mA := checked_approx_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gA0 gAJ hB hfA hc.2
  refine ⟨hg, ha, hw, ⟨hy,hz,hne⟩, g0,gJ,gA0,gAJ,
    checked_coarse_tables _ _ _ _ htR, checked_coarse_tables _ _ _ _ htQ,
    m0,mA,hk,hl,?_,?_⟩
  · apply max_le
    · obtain ⟨_, c, _, hv⟩ := mA.coarseMinimum
      rw [← hv]
      exact abs_nonneg _
    · have hma := (abs_le.mp mA.marginBudget).2
      linarith
  · intro c hc'
    rw [hB] at hc'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨hb0,hbJ⟩ := hbud y hy
    rw [intervened_prefix_value, intervened_prefix_value] at hbJ
    constructor
    · apply le_min
      · exact prefix_value_diff_le_one _ _ _ _ _
      · exact quotient_three_edge_budget _ _ _ _ _ _ _
          (g0.2 p.subject.horizon y) hb0 (gA0.2 p.subject.horizon y)
    · apply le_min
      · exact prefix_value_diff_le_one _ _ _ _ _
      · exact quotient_three_edge_budget _ _ _ _ _ _ _
          (gJ.2 p.subject.horizon y) hbJ (gAJ.2 p.subject.horizon y)

def ComposedApproxQuotientGuarantee (p : FiniteProviderPayload ns nx na)
    (t : PrefixBudgetTables (ns * nx)) (d : ApproxQuotientData ns nx ms mx)
    (w : CoarseCQ1Inputs ms mx na) : Prop :=
  (((SurvivalGuarantee p ∧ CQ1Guarantee p) ∧ TransportGuarantee p) ∧
    (PropertyTableGuarantee p t ∧ PropertyBudgetGuarantee p)) ∧ ApproxQuotientGuarantee p d w

theorem approx_quotient_after_pipeline (p : FiniteProviderPayload ns nx na)
    (t : PrefixBudgetTables (ns * nx)) (d : ApproxQuotientData ns nx ms mx)
    (w : CoarseCQ1Inputs ms mx na)
    (he : ∀ i, providerExternal p i) (hr : ∀ i, providerReceiptValid p i)
    (hc : checkPropertyTables p t = true) (ha : CoarseSourceAdmissible p w)
    (h : checkApproxComposition p d w = true) : ComposedApproxQuotientGuarantee p t d w := by
  have up := property_budget_after_pipeline p t he hr hc
  have hb : MatricesBound p := finite_provider_pipeline_sound p he hr 0
  exact ⟨up, checked_approx_composition p d w hb up.2.2 ha h⟩

/-- Optional, independent actual coarse CQ-1 gates. A margin bound alone never
supplies them; the full finite retention and attained-margin checks execute. -/
theorem checked_approx_coarse_original (p : FiniteProviderPayload ns nx na)
    (d : ApproxQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na)
    (g : ApproxQuotientGuarantee p d w) (η : ℚ)
    (h : checkCQ1 d.geometry.K0 d.geometry.K1 d.geometry.region d.geometry.basin
      d.geometry.comparison d.geometry.propertySet p.subject.horizon η
      d.coarseOriginalMargin w.firstStart w.secondStart = true) :
    RealizedPairCQ1 (inducedMatrix w.base) (inducedMatrix w.treated)
      d.geometry.region d.geometry.basin d.geometry.comparison d.geometry.propertySet
      p.subject.horizon η d.coarseOriginalMargin := by
  rw [g.sourceBound.1, g.sourceBound.2.1] at h
  exact checked_realized_pair_cq1 _ _ _ _ _ _ _ _ _ _ _ h

theorem checked_approx_coarse_approximate (p : FiniteProviderPayload ns nx na)
    (d : ApproxQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na)
    (g : ApproxQuotientGuarantee p d w) (η : ℚ)
    (h : checkCQ1 d.geometry.A0 d.geometry.A1 d.geometry.region d.geometry.basin
      d.geometry.comparison d.geometry.propertySet p.subject.horizon η
      d.coarseApproximateMargin w.firstStart w.secondStart = true) :
    RealizedPairCQ1 (inducedMatrix w.approxBase) (inducedMatrix w.approxTreated)
      d.geometry.region d.geometry.basin d.geometry.comparison d.geometry.propertySet
      p.subject.horizon η d.coarseApproximateMargin := by
  rw [g.sourceBound.2.2.1, g.sourceBound.2.2.2] at h
  exact checked_realized_pair_cq1 _ _ _ _ _ _ _ _ _ _ _ h


/-- Link the independently checked attained finite minimum to the original
constitutiveMargin of the actual realized model and comparison object.
Positivity and persistence are not required for this equality. -/
theorem realized_margin_eq_of_finite_minimum (K J : RationalMarkovMatrix n)
    (R basin B Q : Finset (Fin n)) (L : ℕ) (a : ℚ)
    (D : ConstitutiveComparisonSet (realizedModel K) (spec R basin))
    (hD : D.states = liftSet B)
    (h : FiniteMarginWitness B (finiteEffect K J Q L) a) :
    constitutiveMargin (realizedModel K) (spec R basin) (researchActionFamily K)
      ((prefixScore Q L).toRegimeProperty L) D (rationalStrategicIntervention K J) = (a : ℝ) := by
  obtain ⟨hl, x, hx, hatt⟩ := h
  unfold finiteEffect at hl hatt
  unfold constitutiveMargin
  rw [hD]
  apply le_antisymm
  · apply csInf_le
    · exact ⟨0, by rintro r ⟨y, -, rfl⟩; exact constitutiveEffect_nonneg _ _ _ _⟩
    · refine ⟨decode x, hx, ?_⟩
      rw [effect_eq, encode_decode]
      exact_mod_cast hatt
  · have hlower : ∀ r ∈ constitutiveEffect (realizedModel K) ((prefixScore Q L).toRegimeProperty L)
          (rationalStrategicIntervention K J) '' liftSet B, (a : ℝ) ≤ r := by
      rintro r ⟨y, hy, rfl⟩
      rw [effect_eq]
      exact_mod_cast hl (encode y) hy
    exact le_csInf ⟨_, decode x, hx, rfl⟩ hlower

/-- An actual comparison-domain correspondence with two attained margins.
This is not a claim that the original and compressed strategic primitives
intertwine, nor an Exact GR/PR assertion. -/
def RealizedPairMarginBudget (K J : RationalMarkovMatrix n) (C D : RationalMarkovMatrix m)
    (R basin B Q : Finset (Fin n)) (Rc basinc Bc Qc : Finset (Fin m))
    (L : ℕ) (a b e : ℚ) : Prop :=
  ∃ E : ConstitutiveComparisonSet (realizedModel K) (spec R basin),
    ∃ F : ConstitutiveComparisonSet (realizedModel C) (spec Rc basinc),
      E.states = liftSet B ∧ F.states = liftSet Bc ∧
      constitutiveMargin (realizedModel K) (spec R basin) (researchActionFamily K)
        ((prefixScore Q L).toRegimeProperty L) E (rationalStrategicIntervention K J) = (a : ℝ) ∧
      constitutiveMargin (realizedModel C) (spec Rc basinc) (researchActionFamily C)
        ((prefixScore Qc L).toRegimeProperty L) F (rationalStrategicIntervention C D) = (b : ℝ) ∧
      |constitutiveMargin (realizedModel K) (spec R basin) (researchActionFamily K)
          ((prefixScore Q L).toRegimeProperty L) E (rationalStrategicIntervention K J) -
        constitutiveMargin (realizedModel C) (spec Rc basinc) (researchActionFamily C)
          ((prefixScore Qc L).toRegimeProperty L) F (rationalStrategicIntervention C D)| ≤ (e : ℝ)

theorem realized_pair_margin_budget_of_minima
    (K J : RationalMarkovMatrix n) (C D : RationalMarkovMatrix m)
    (R basin B Q : Finset (Fin n)) (Rc basinc Bc Qc : Finset (Fin m))
    (L : ℕ) (q : Fin n → Fin m) (a b e : ℚ)
    (E : ConstitutiveComparisonSet (realizedModel K) (spec R basin))
    (F : ConstitutiveComparisonSet (realizedModel C) (spec Rc basinc))
    (hE : E.states = liftSet B) (hF : F.states = liftSet Bc)
    (hp : ApproxPairGuarantee B Bc q (finiteEffect K J Q L) (finiteEffect C D Qc L) a b e) :
    RealizedPairMarginBudget K J C D R basin B Q Rc basinc Bc Qc L a b e := by
  have ha := realized_margin_eq_of_finite_minimum K J R basin B Q L a E hE hp.fineMinimum
  have hb := realized_margin_eq_of_finite_minimum C D Rc basinc Bc Qc L b F hF hp.coarseMinimum
  refine ⟨E,F,hE,hF,ha,hb,?_⟩
  rw [ha,hb]
  exact_mod_cast hp.marginBudget

/-- A separately checked CQ-1 certificate on each side supplies the required
original comparison objects. The margin budget is still obtained from the
four-role quotient calculation, not from either positivity claim. -/
theorem checked_realized_pair_margin_budget
    (K J : RationalMarkovMatrix n) (C D : RationalMarkovMatrix m)
    (R basin B Q : Finset (Fin n)) (Rc basinc Bc Qc : Finset (Fin m))
    (L : ℕ) (q : Fin n → Fin m) (η ηc a b e : ℚ)
    (hf : RealizedPairCQ1 K J R basin B Q L η a)
    (hc : RealizedPairCQ1 C D Rc basinc Bc Qc L ηc b)
    (hp : ApproxPairGuarantee B Bc q (finiteEffect K J Q L) (finiteEffect C D Qc L) a b e) :
    RealizedPairMarginBudget K J C D R basin B Q Rc basinc Bc Qc L a b e := by
  obtain ⟨E,hE,_,_⟩ := hf
  obtain ⟨F,hF,_,_⟩ := hc
  exact realized_pair_margin_budget_of_minima K J C D R basin B Q Rc basinc Bc Qc L q a b e E F hE hF hp

end PermanssonResearch.Composition
