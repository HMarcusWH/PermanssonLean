import PermanssonResearch.PartialObservation.ConditionalBelief
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Support

/-! A supported null observation can be exceptional for one sensor and certain for another.
Measurability of a version alone supplies no continuity. -/
namespace PermanssonResearch.PartialObservation.ObservationExceptions
open MeasureTheory Set Filter

noncomputable def diffuse : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure diffuse := by
  constructor
  simp [diffuse, Real.volume_Ioo]

instance : NullSingletonClass diffuse := by
  unfold diffuse
  infer_instance

theorem supported_null_point :
    (1/2 : ℝ) ∈ diffuse.support ∧ diffuse {(1/2 : ℝ)} = 0 := by
  constructor
  · apply Measure.interior_inter_support (μ := (volume : Measure ℝ))
    constructor
    · rw [isOpen_Ioo.interior_eq]
      constructor <;> norm_num
    · simp [Measure.support_eq_univ]
  · simp

noncomputable def exceptional (x : ℝ) : ℝ := if x = 1/2 then 1 else 0

theorem measurable_exceptional : Measurable exceptional :=
  Measurable.ite (measurableSet_singleton (1/2 : ℝ)) measurable_const measurable_const

theorem agreement_depends_on_sensor :
    (exceptional =ᵐ[diffuse] (fun _ => 0)) ∧
    ¬ (exceptional =ᵐ[Measure.dirac (1/2 : ℝ)] (fun _ => 0)) := by
  constructor
  · filter_upwards [diffuse.ae_ne (1/2 : ℝ)] with x hx using (ite_eq_right hx)
  · simp [Filter.EventuallyEq, exceptional]

theorem pointwise_promotion_false : ¬ ∀ x, exceptional x = 0 := by
  intro h
  have := h (1/2)
  simpa [exceptional] using this

theorem measurable_version_not_continuous : ¬ Continuous exceptional := by
  intro hc
  have he : exceptional =ᵐ[(volume : Measure ℝ)] (fun _ => 0) := by
    filter_upwards [(volume : Measure ℝ).ae_ne (1/2 : ℝ)] with x hx using (ite_eq_right hx)
  have eq := Measure.eq_of_ae_eq he hc continuous_const
  exact pointwise_promotion_false (congrFun eq)

end PermanssonResearch.PartialObservation.ObservationExceptions
