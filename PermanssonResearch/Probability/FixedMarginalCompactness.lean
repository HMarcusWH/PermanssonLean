import PermanssonResearch.Probability.FirstMomentKantorovichDuality
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! M-08b: genuine fixed-marginal probability laws. The admissible family,
not the whole probability space, is weakly compact under the Polish hypotheses.
The original IntegrableCoupling and couplingW1 are preserved. -/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace PermanssonResearch.Probability.FirstMomentAttainment
set_option autoImplicit false
noncomputable section

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

def fixedMarginalCouplings (μ ν : ProbabilityMeasure Y) :
    Set (ProbabilityMeasure (Y × Y)) :=
  {γ | γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν}

def asProbabilityCoupling {μ ν : Measure Y} (γ : IntegrableCoupling μ ν) :
    ProbabilityMeasure (Y × Y) := ⟨γ.law, γ.isProbability⟩

theorem integrableCoupling_mem_fixedMarginalCouplings {μ ν : ProbabilityMeasure Y}
    (γ : IntegrableCoupling (μ : Measure Y) (ν : Measure Y)) :
    asProbabilityCoupling γ ∈ fixedMarginalCouplings μ ν := by
  constructor
  · apply ProbabilityMeasure.toMeasure_injective
    exact γ.first
  · apply ProbabilityMeasure.toMeasure_injective
    exact γ.second

theorem fixedMarginalCouplings_first {μ ν : ProbabilityMeasure Y}
    {γ : ProbabilityMeasure (Y × Y)} (hγ : γ ∈ fixedMarginalCouplings μ ν) :
    (γ : Measure (Y × Y)).map Prod.fst = (μ : Measure Y) := by
  exact congrArg (fun p : ProbabilityMeasure Y => (p : Measure Y)) hγ.1

theorem fixedMarginalCouplings_second {μ ν : ProbabilityMeasure Y}
    {γ : ProbabilityMeasure (Y × Y)} (hγ : γ ∈ fixedMarginalCouplings μ ν) :
    (γ : Measure (Y × Y)).map Prod.snd = (ν : Measure Y) := by
  exact congrArg (fun p : ProbabilityMeasure Y => (p : Measure Y)) hγ.2

def toIntegrableCoupling (μ ν : ProbabilityMeasure Y)
    (γ : ProbabilityMeasure (Y × Y)) (hγ : γ ∈ fixedMarginalCouplings μ ν)
    (y0 : Y) (hμ : Integrable (fun y => dist y y0) (μ : Measure Y))
    (hν : Integrable (fun y => dist y y0) (ν : Measure Y)) :
    IntegrableCoupling (μ : Measure Y) (ν : Measure Y) where
  law := γ
  isProbability := inferInstance
  first := fixedMarginalCouplings_first hγ
  second := fixedMarginalCouplings_second hγ
  cost_integrable := FinitePartition.distance_integrable_of_marginals
    (μ : Measure Y) (ν : Measure Y) (γ : Measure (Y × Y))
    (fixedMarginalCouplings_first hγ) (fixedMarginalCouplings_second hγ) y0 hμ hν

theorem fixedMarginalCouplings_nonempty (μ ν : ProbabilityMeasure Y)
    (y0 : Y) (hμ : Integrable (fun y => dist y y0) (μ : Measure Y))
    (hν : Integrable (fun y => dist y y0) (ν : Measure Y)) :
    (fixedMarginalCouplings μ ν).Nonempty := by
  obtain ⟨γ⟩ := firstMoment_coupling_nonempty (μ : Measure Y) (ν : Measure Y) y0 hμ hν
  exact ⟨asProbabilityCoupling γ, integrableCoupling_mem_fixedMarginalCouplings γ⟩

theorem fixedMarginalCouplings_closed (μ ν : ProbabilityMeasure Y) :
    IsClosed (fixedMarginalCouplings μ ν) := by
  have hf : Continuous (fun γ : ProbabilityMeasure (Y × Y) => γ.map Prod.fst) :=
    ProbabilityMeasure.continuous_map (continuous_fst : Continuous (Prod.fst : Y × Y → Y))
  have hs : Continuous (fun γ : ProbabilityMeasure (Y × Y) => γ.map Prod.snd) :=
    ProbabilityMeasure.continuous_map (continuous_snd : Continuous (Prod.snd : Y × Y → Y))
  exact (isClosed_eq hf continuous_const).inter (isClosed_eq hs continuous_const)

theorem coupling_compl_prod_le {μ ν : ProbabilityMeasure Y}
    {γ : ProbabilityMeasure (Y × Y)} (hγ : γ ∈ fixedMarginalCouplings μ ν)
    {K L : Set Y} (hK : MeasurableSet K) (hL : MeasurableSet L) :
    (γ : Measure (Y × Y)) (K ×ˢ L)ᶜ ≤ (μ : Measure Y) Kᶜ + (ν : Measure Y) Lᶜ := by
  classical
  have hsub : (K ×ˢ L)ᶜ ⊆ Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_union, Set.mem_preimage] at hz ⊢
    tauto
  have h1 : (γ : Measure (Y × Y)) (Prod.fst ⁻¹' Kᶜ) = (μ : Measure Y) Kᶜ := by
    rw [← Measure.map_apply measurable_fst hK.compl, fixedMarginalCouplings_first hγ]
  have h2 : (γ : Measure (Y × Y)) (Prod.snd ⁻¹' Lᶜ) = (ν : Measure Y) Lᶜ := by
    rw [← Measure.map_apply measurable_snd hL.compl, fixedMarginalCouplings_second hγ]
  calc
    _ ≤ (γ : Measure (Y × Y)) (Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ) := measure_mono hsub
    _ ≤ _ := by
      rw [← h1, ← h2]
      exact measure_union_le _ _

variable [CompleteSpace Y]

theorem fixedMarginalCouplings_tight (μ ν : ProbabilityMeasure Y) :
    IsTightMeasureSet {((γ : ProbabilityMeasure (Y × Y)) : Measure (Y × Y)) |
      γ ∈ fixedMarginalCouplings μ ν} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let δ : ℝ≥0∞ := ε * ((1/2 : ℝ≥0) : ℝ≥0∞)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hsplit : δ + δ = ε := by
    dsimp [δ]
    rw [← mul_add, ← ENNReal.coe_add]
    have h : (1/2 : ℝ≥0) + 1/2 = 1 := by norm_num
    rw [h, ENNReal.coe_one, mul_one]
  have htμ : IsTightMeasureSet {(μ : Measure Y)} := isTightMeasureSet_singleton
  have htν : IsTightMeasureSet {(ν : Measure Y)} := isTightMeasureSet_singleton
  obtain ⟨K,hK,hμ⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htμ δ hδ
  obtain ⟨L,hL,hν⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htν δ hδ
  refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
  rintro θ ⟨γ,hγ,rfl⟩
  calc
    _ ≤ (μ : Measure Y) Kᶜ + (ν : Measure Y) Lᶜ :=
      coupling_compl_prod_le hγ hK.isClosed.measurableSet hL.isClosed.measurableSet
    _ ≤ δ + δ := add_le_add (hμ _ (by simp)) (hν _ (by simp))
    _ = ε := hsplit

theorem fixedMarginalCouplings_compact (μ ν : ProbabilityMeasure Y) :
    IsCompact (fixedMarginalCouplings μ ν) := by
  have hc : IsCompact (closure (fixedMarginalCouplings μ ν)) :=
    isCompact_closure_of_isTightMeasureSet (fixedMarginalCouplings_tight μ ν)
  rwa [(fixedMarginalCouplings_closed μ ν).closure_eq] at hc

end
end PermanssonResearch.Probability.FirstMomentAttainment
