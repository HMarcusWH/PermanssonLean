import PermanssonResearch.ContinuousTime.CalendarOccupation
import PermanssonResearch.MultipleLimit.CanonicalClassWeights

/-! Actual, unconditional finite class occupancy and shared-clock property transport. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open MultipleLimit.KernelCommunication MultipleLimit.CanonicalClassSelector
open MultipleLimit.CanonicalClassWeights MultipleLimit.FiniteCanonicalPath

variable {Y : Type*} [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y] [Nonempty Y]

theorem eventual_class_score (K : Kernel Y Y) [IsMarkovKernel K] (μ : ProbabilityMeasure Y)
    (f : Y → ℝ) (hc : ∀ i j, j ∈ CommunicatingClass K i → f j = f i) :
    ∀ᵐ z ∂canonicalPathLaw K μ.toMeasure, ∃ N, ∀ k ≥ N, f (z k) = f (selectedRepresentative K z) := by
  filter_upwards [selected_class_eventual_ae K μ] with z hz
  obtain ⟨N,hN⟩ := hz
  exact ⟨N, fun k hk => hc _ _ (hN k hk)⟩

/-- Every finite canonical chain, from any initial mixture, selects a single random
class value. A periodic recurrent component is allowed. -/
theorem calendar_selected_class (r : PositiveRate) (K : Kernel Y Y) [IsMarkovKernel K]
    (μ : ProbabilityMeasure Y) (f : Y → ℝ) (hc : ∀ i j, j ∈ CommunicatingClass K i → f j = f i) :
    ∀ᵐ p ∂uniformSequence.prod (canonicalPathLaw K μ.toMeasure),
      Tendsto (fun t => (clockOf r p.1).elapsedScore p.2 f t / t) atTop (𝓝 (f (selectedRepresentative K p.2))) :=
  actual_class_occupation r _ f _ (eventual_class_score K μ f hc)

theorem calendar_expected_class (r : PositiveRate) (K : Kernel Y Y) [IsMarkovKernel K]
    (μ : ProbabilityMeasure Y) (f : Y → ℝ) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1)
    (hc : ∀ i j, j ∈ CommunicatingClass K i → f j = f i) :
    Tendsto (fun t => ∫ p, (clockOf r p.1).elapsedScore p.2 f t / t
      ∂uniformSequence.prod (canonicalPathLaw K μ.toMeasure)) atTop
      (𝓝 (∑ i : Y, (canonicalPathLaw K μ.toMeasure).real ((selectedRepresentative K) ⁻¹' {i}) * f i)) := by
  have hf : Measurable f := measurable_of_finite _
  have he := expected_class_occupation r _ f hf hf0 hf1 _ (eventual_class_score K μ f hc)
  have hsel := selectedRepresentative_measurable K
  have hi : Integrable f ((canonicalPathLaw K μ.toMeasure).map (selectedRepresentative K)) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun i => by simpa [abs_of_nonneg (hf0 i)] using hf1 i)
  rw [← integral_map hsel.aemeasurable hf.aestronglyMeasurable, integral_fintype hi] at he
  simpa only [map_measureReal_apply hsel (measurableSet_singleton _), smul_eq_mul] using he

section Quotient
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

omit [MeasurableSpace A] [MeasurableSpace B] in
/-- The quotient clock is literally shared. Every holding interval, including the
unfinished interval, is preserved for properties pulled back along the state map. -/
theorem quotient_elapsed (q : A → B) (c : ArrivalClock) (z : ℕ → A) (f : B → ℝ) (t : ℝ) :
    c.elapsedScore z (f ∘ q) t = c.elapsedScore (q ∘ z) f t := rfl

theorem quotient_path_law (q : A → B) (hq : Measurable q)
    (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ] (r : PositiveRate) :
    (uniformSequence.prod μ).map (fun p t => q (visibleAt r t p)) =
      (uniformSequence.prod (μ.map (fun z => q ∘ z))).map (fun p t => visibleAt r t p) := by
  have hmap : Measurable (fun z : ℕ → A => q ∘ z) := Measurable.of_eval fun n => hq.comp (measurable_pi_apply n)
  have hh := Measure.map_prod_map uniformSequence μ measurable_id hmap
  rw [Measure.map_id] at hh
  rw [hh, Measure.map_map (Measurable.of_eval (measurable_visibleAt r)) (measurable_id.prodMap hmap)]
  rfl

end Quotient
end PermanssonResearch.ContinuousTime
