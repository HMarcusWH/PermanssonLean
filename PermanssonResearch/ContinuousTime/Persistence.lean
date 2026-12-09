import PermanssonResearch.ContinuousTime.ActualClockPath

namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory PermanssonLean Set

/-- All virtual ticks occur at finite times and all times read a virtual
    tick index. Hence never exiting is exactly the original skeleton event. -/
theorem always_iff_skeleton {Y : Type*} (c : ArrivalClock) (z : ℕ → Y) (B : Set Y) :
    (∀ t : ℝ, 0 ≤ t → c.eval z t ∈ B) ↔ ∀ n, z n ∈ B := by
  constructor
  · intro h n
    cases n with
    | zero => simpa [ArrivalClock.eval] using h 0 le_rfl
    | succ k =>
      have hpos := c.first_pos.le.trans (c.increasing.monotone (Nat.zero_le k))
      simpa [ArrivalClock.eval] using h (c.arrival k) hpos
  · intro h t _
    exact h _

theorem never_exit_law {S X A : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]
    (M : StrategicWorldModel S X A) (μ : Measure (JointState S X)) [IsProbabilityMeasure μ]
    (r : PositiveRate) {B : Set (JointState S X)} (hB : MeasurableSet B) :
    clockSkeletonLaw M μ {w | ∀ t : ℝ, 0 ≤ t → visibleAt r t w ∈ B} =
      M.pathLaw μ {z | ∀ n, z n ∈ B} := by
  have he : {w : (ℕ → ℝ) × (ℕ → JointState S X) | ∀ t : ℝ, 0 ≤ t → visibleAt r t w ∈ B} =
      Prod.snd ⁻¹' {z | ∀ n, z n ∈ B} := by
    ext w
    exact always_iff_skeleton (clockOf r w.1) w.2 B
  have hm : MeasurableSet {z : ℕ → JointState S X | ∀ n, z n ∈ B} := by
    rw [Set.ofPred_forall]
    exact .iInter fun n => (measurable_pi_apply n) hB
  rw [he, clockSkeletonLaw, ← Measure.map_apply measurable_snd hm, Measure.map_snd_prod]
  simp

/-- A realized clock that switches at each tick can return between two
    observations. At the second arrival its endpoint is inside after a genuine exit. -/
theorem return_after_exit (c : ArrivalClock) :
    let z := fun n : ℕ => n % 2
    c.eval z (c.arrival 1) = 0 ∧ ¬ ∀ s ∈ Icc 0 (c.arrival 1), c.eval z s = 0 := by
  constructor
  · simp [ArrivalClock.eval]
  · intro h
    have hh := h (c.arrival 0) ⟨c.first_pos.le, c.increasing.monotone (by decide : 0 ≤ 1)⟩
    simp [ArrivalClock.eval] at hh

end PermanssonResearch.ContinuousTime
