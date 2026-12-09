import PermanssonLean.StrategicWorld.PathLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Independent uniforms and the actual typed skeleton on one probability space.
    Inter-arrivals use the inverse exponential distribution. -/

namespace PermanssonResearch.ContinuousTime

open MeasureTheory ProbabilityTheory Set PermanssonLean

noncomputable def uniform01 : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure uniform01 := by
  constructor
  simp [uniform01, Real.volume_Ioo]

noncomputable def uniformSequence : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => uniform01)

instance : IsProbabilityMeasure uniformSequence := by unfold uniformSequence; infer_instance

/-- Validity is enforced at the clock boundary. -/
structure PositiveRate where
  val : ℝ
  pos : 0 < val

noncomputable def waitTime (r : PositiveRate) (u : ℝ) : ℝ := -Real.log u / r.val

theorem wait_positive (r : PositiveRate) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    0 < waitTime r u := div_pos (neg_pos.mpr (Real.log_neg hu.1 hu.2)) r.pos

theorem wait_tail (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) :
    uniform01 {u | t < waitTime r u} = ENNReal.ofReal (Real.exp (-(r.val * t))) := by
  classical
  have hm : MeasurableSet {u | t < waitTime r u} :=
    measurableSet_lt measurable_const (Real.measurable_log.neg.div_const _)
  rw [uniform01, Measure.restrict_apply hm]
  have hset : {u | t < waitTime r u} ∩ Ioo 0 1 = Ioo 0 (Real.exp (-(r.val * t))) := by
    ext u
    constructor
    · rintro ⟨h, hu, _⟩
      change t < -Real.log u / r.val at h
      refine ⟨hu, (Real.log_lt_iff_lt_exp hu).mp ?_⟩
      have hh := (lt_div_iff₀ r.pos).mp h
      linarith [mul_comm t r.val]
    · rintro ⟨hu, h⟩
      have he : Real.exp (-(r.val * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg r.pos.le ht))
      refine ⟨(lt_div_iff₀ r.pos).mpr ?_, hu, h.trans_le he⟩
      have hh := (Real.log_lt_iff_lt_exp hu).mpr h
      linarith [mul_comm t r.val]
  rw [hset, Real.volume_Ioo, sub_zero]

variable {S X A : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]

noncomputable def clockSkeletonLaw (M : StrategicWorldModel S X A)
    (μ : Measure (JointState S X)) [IsProbabilityMeasure μ] :
    Measure ((ℕ → ℝ) × (ℕ → JointState S X)) :=
  uniformSequence.prod (M.pathLaw μ)

theorem independent_clock_skeleton (M : StrategicWorldModel S X A)
    (μ : Measure (JointState S X)) [IsProbabilityMeasure μ] :
    IndepFun Prod.fst Prod.snd (clockSkeletonLaw M μ) :=
  indepFun_prod measurable_id measurable_id

end PermanssonResearch.ContinuousTime
