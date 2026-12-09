import PermanssonLean.Regime.Occupation
import Mathlib.Tactic

/-! Optional point-start richness of the frozen descriptor laws. -/

namespace PermanssonResearch.Nontriviality

open MeasureTheory PermanssonLean PermanssonLean.RegimeSpecification

variable {S X A H : Type*} [MeasurableSpace S] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace H]

/-- A same-start difference at strictly positive times. -/
def ForwardDescriptorRichness (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) : Prop :=
  ∃ y ∈ spec.basin, ∃ t u : ℕ, descriptorLaw M spec (diracProba y) (t+1) ≠
    descriptorLaw M spec (diracProba y) (u+1)

theorem forward_nondegenerate {M : StrategicWorldModel S X A}
    {spec : RegimeSpecification (JointState S X) H} (h : ForwardDescriptorRichness M spec) :
    IsDescriptorNondegenerate M spec := by
  obtain ⟨y, hy, t, u, hne⟩ := h
  exact ⟨y,hy,t+1,y,hy,u+1,hne⟩

/-- The measured separation can for example be a measurable-event probability.
The same positive threshold works for every point of the nonempty basin. -/
def UniformForwardRichness (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) (score : ProbabilityMeasure H → ℝ)
    (gap : ℝ) : Prop :=
  spec.basin.Nonempty ∧ 0 < gap ∧ ∀ y ∈ spec.basin, ∃ t u : ℕ,
    gap ≤ |score (descriptorLaw M spec (diracProba y) (t+1)) -
           score (descriptorLaw M spec (diracProba y) (u+1))|

theorem uniform_forward {M : StrategicWorldModel S X A}
    {spec : RegimeSpecification (JointState S X) H} {score gap}
    (h : UniformForwardRichness M spec score gap) : ForwardDescriptorRichness M spec := by
  obtain ⟨⟨y, hy⟩, hpos, hall⟩ := h
  obtain ⟨t, u, hgap⟩ := hall y hy
  refine ⟨y,hy,t,u,fun heq => ?_⟩
  rw [heq, sub_self, abs_zero] at hgap
  exact (not_lt_of_ge hgap) hpos

/-- A transported scalar witness retains a strict separation under two
individually bounded score errors. -/
theorem approximate_scores_separate {a b a' b' e f : ℝ} (ha : |a - a'| ≤ e)
    (hb : |b - b'| ≤ f) (hgap : e + f < |a - b|) : a' ≠ b' := by
  rintro rfl
  have ht := abs_sub_le a a' b
  rw [abs_sub_comm a' b] at ht
  linarith

end PermanssonResearch.Nontriviality
