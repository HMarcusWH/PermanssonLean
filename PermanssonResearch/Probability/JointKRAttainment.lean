import PermanssonResearch.Probability.OptimalCouplingAttainment
import PermanssonResearch.Probability.KRComplementaryEquality

/-! Unconditional joint optimality on the explicit Polish first-moment scope.
The existing general dual attainment and conditional complementary equality
are composed without modifying either theorem or the bounded KR test class. -/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology
namespace PermanssonResearch.Probability.FirstMomentAttainment
set_option autoImplicit false

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [CompleteSpace Y]

theorem firstMoment_exists_optimal_kr_pair (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (y0 : Y)
    (hμ : Integrable (fun y => dist y y0) μ)
    (hν : Integrable (fun y => dist y y0) ν) :
    ∃ (γ : IntegrableCoupling μ ν) (f : Y → ℝ),
      γ.cost = couplingW1 μ ν ∧ f ∈ normalizedPotentials y0 ∧
      Integrable f μ ∧ Integrable f ν ∧ signedDual μ ν f = couplingW1 μ ν ∧
      (∀ᵐ z ∂γ.law, f z.1 - f z.2 = dist z.1 z.2) := by
  obtain ⟨γ,hγ⟩ := firstMoment_exists_optimal_coupling μ ν y0 hμ hν
  obtain ⟨f,hf,h1,h2,hd,hc⟩ := exists_potential_for_optimal_coupling μ ν γ y0 hμ hν hγ
  exact ⟨γ,f,hγ,hf,h1,h2,hd,hc⟩

end PermanssonResearch.Probability.FirstMomentAttainment
