import PermanssonResearch.Probability.FixedMarginalCompactness
import Mathlib.Topology.Semicontinuity.Basic

/-! M-08b: lower semicontinuity of the actual transport cost on the fixed
marginal class, and attainment of the original infimum. No optimal-coupling
premise, bounded metric, compact carrier or continuity of unbounded integrals
on the entire probability-measure space is assumed. -/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace PermanssonResearch.Probability.FirstMomentAttainment
set_option autoImplicit false
noncomputable section

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

def truncatedTransportCost (n : ℕ) : BoundedContinuousFunction (Y × Y) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z : Y × Y => min (dist z.1 z.2) (n : ℝ),
      (continuous_fst.dist continuous_snd).min continuous_const⟩
    (n : ℝ) (by
      intro x y
      change dist (min (dist x.1 x.2) (n : ℝ)) (min (dist y.1 y.2) (n : ℝ)) ≤ _
      rw [Real.dist_eq]
      have hnx : 0 ≤ min (dist x.1 x.2) (n : ℝ) :=
        le_min dist_nonneg (Nat.cast_nonneg n)
      have hny : 0 ≤ min (dist y.1 y.2) (n : ℝ) :=
        le_min dist_nonneg (Nat.cast_nonneg n)
      have hx := min_le_right (dist x.1 x.2) (n : ℝ)
      have hy := min_le_right (dist y.1 y.2) (n : ℝ)
      exact abs_le.mpr ⟨by linarith, by linarith⟩)

theorem truncatedTransportCost_apply (n : ℕ) (z : Y × Y) :
    truncatedTransportCost n z = min (dist z.1 z.2) (n : ℝ) := rfl

def truncatedCost (n : ℕ) (γ : ProbabilityMeasure (Y × Y)) : ℝ :=
  ∫ z, truncatedTransportCost n z ∂(γ : Measure (Y × Y))

def transportCost (γ : ProbabilityMeasure (Y × Y)) : ℝ :=
  ∫ z, dist z.1 z.2 ∂(γ : Measure (Y × Y))

theorem truncatedCost_continuous (n : ℕ) :
    Continuous (truncatedCost (Y := Y) n) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction (truncatedTransportCost n)

theorem truncatedTransportCost_integrable (n : ℕ) (γ : ProbabilityMeasure (Y × Y))
    (hi : Integrable (fun z : Y × Y => dist z.1 z.2) (γ : Measure (Y × Y))) :
    Integrable (truncatedTransportCost n) (γ : Measure (Y × Y)) := by
  apply hi.mono' (truncatedTransportCost n).continuous.measurable.aestronglyMeasurable
  apply ae_of_all
  intro z
  rw [truncatedTransportCost_apply, Real.norm_eq_abs,
    abs_of_nonneg (le_min dist_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity))]
  exact min_le_left _ _

theorem truncatedCost_le_cost (n : ℕ) (γ : ProbabilityMeasure (Y × Y))
    (hi : Integrable (fun z : Y × Y => dist z.1 z.2) (γ : Measure (Y × Y))) :
    truncatedCost n γ ≤ transportCost γ := by
  apply integral_mono (truncatedTransportCost_integrable n γ hi) hi
  intro z
  rw [truncatedTransportCost_apply]
  exact min_le_left _ _

theorem truncatedTransportCost_tendsto (z : Y × Y) :
    Tendsto (fun n : ℕ => truncatedTransportCost n z) atTop (𝓝 (dist z.1 z.2)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (dist z.1 z.2)
  apply Metric.tendsto_atTop.2
  intro ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [truncatedTransportCost_apply, min_eq_left (hN.trans hn'), dist_self]
  exact hε

theorem truncatedCost_tendsto (γ : ProbabilityMeasure (Y × Y))
    (hi : Integrable (fun z : Y × Y => dist z.1 z.2) (γ : Measure (Y × Y))) :
    Tendsto (fun n : ℕ => truncatedCost n γ) atTop (𝓝 (transportCost γ)) := by
  exact tendsto_integral_of_dominated_convergence
    (μ := (γ : Measure (Y × Y))) (F := fun n => fun z => truncatedTransportCost n z)
    (f := fun z => dist z.1 z.2) (fun z => dist z.1 z.2)
    (fun n => (truncatedTransportCost n).continuous.measurable.aestronglyMeasurable)
    hi (fun n => ae_of_all _ fun z => by
      rw [truncatedTransportCost_apply, Real.norm_eq_abs,
        abs_of_nonneg (le_min dist_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity))]
      exact min_le_left _ _)
    (ae_of_all _ truncatedTransportCost_tendsto)

theorem cost_eq_iSup_truncatedCost (γ : ProbabilityMeasure (Y × Y))
    (hi : Integrable (fun z : Y × Y => dist z.1 z.2) (γ : Measure (Y × Y))) :
    transportCost γ = ⨆ n : ℕ, truncatedCost n γ := by
  have hle : ∀ n : ℕ, truncatedCost n γ ≤ transportCost γ :=
    fun n => truncatedCost_le_cost n γ hi
  have hb : BddAbove (range (fun n : ℕ => truncatedCost n γ)) :=
    ⟨transportCost γ, by rintro x ⟨n,rfl⟩; exact hle n⟩
  apply le_antisymm
  · exact le_of_tendsto' (truncatedCost_tendsto γ hi) (fun n => le_ciSup hb n)
  · exact ciSup_le hle

theorem cost_lowerSemicontinuousOn (μ ν : ProbabilityMeasure Y)
    (y0 : Y) (hμ : Integrable (fun y => dist y y0) (μ : Measure Y))
    (hν : Integrable (fun y => dist y y0) (ν : Measure Y)) :
    LowerSemicontinuousOn transportCost (fixedMarginalCouplings μ ν) := by
  have hi (γ : ProbabilityMeasure (Y × Y)) (hγ : γ ∈ fixedMarginalCouplings μ ν) :
      Integrable (fun z : Y × Y => dist z.1 z.2) (γ : Measure (Y × Y)) :=
    (toIntegrableCoupling μ ν γ hγ y0 hμ hν).cost_integrable
  have hs : LowerSemicontinuousOn (fun γ : ProbabilityMeasure (Y × Y) =>
      ⨆ n : ℕ, truncatedCost n γ) (fixedMarginalCouplings μ ν) := by
    apply lowerSemicontinuousOn_ciSup
    · intro γ hγ
      exact ⟨transportCost γ, by
        rintro x ⟨n,rfl⟩
        exact truncatedCost_le_cost n γ (hi γ hγ)⟩
    · intro n
      exact (truncatedCost_continuous n).continuousOn.lowerSemicontinuousOn
  intro γ hγ
  refine LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hs γ hγ) hγ ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  exact (cost_eq_iSup_truncatedCost θ (hi θ hθ)).symm

variable [CompleteSpace Y]

/-- Attainment of the original measure-valued coupling infimum. Completeness,
second countability and Borel measurability are explicit. -/
theorem firstMoment_exists_optimal_coupling (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (y0 : Y)
    (hμ : Integrable (fun y => dist y y0) μ)
    (hν : Integrable (fun y => dist y y0) ν) :
    ∃ γ : IntegrableCoupling μ ν, γ.cost = couplingW1 μ ν := by
  let μp : ProbabilityMeasure Y := ⟨μ, inferInstance⟩
  let νp : ProbabilityMeasure Y := ⟨ν, inferInstance⟩
  obtain ⟨γ,hγ,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (fixedMarginalCouplings_nonempty μp νp y0 hμ hν)
    (fixedMarginalCouplings_compact μp νp)
    (cost_lowerSemicontinuousOn μp νp y0 hμ hν)
  let η : IntegrableCoupling μ ν := toIntegrableCoupling μp νp γ hγ y0 hμ hν
  refine ⟨η, le_antisymm ?_ ?_⟩
  · apply le_csInf
    · exact ⟨η.cost, η, rfl⟩
    · rintro c ⟨ξ,rfl⟩
      have hξ : asProbabilityCoupling ξ ∈ fixedMarginalCouplings μp νp :=
        integrableCoupling_mem_fixedMarginalCouplings (μ := μp) (ν := νp) ξ
      exact (isMinOn_iff.mp hmin) (asProbabilityCoupling ξ) hξ
  · exact csInf_le ⟨0, by rintro c ⟨ξ,rfl⟩; exact ξ.cost_nonneg⟩ ⟨η,rfl⟩

end
end PermanssonResearch.Probability.FirstMomentAttainment
