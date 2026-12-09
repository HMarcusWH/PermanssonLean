import PermanssonResearch.ContinuousTime.ExtendedClock.Scope
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Actual physical path and holding laws for the positive-dwell semi-Markov slice.
The source measure is a law on complete embedded trajectories.  Any causal or Markov
interpretation of that source law must be established separately. -/

namespace PermanssonResearch.ContinuousTime.ExtendedClock

open Set MeasureTheory

namespace HoldingModel

variable {Y : Type*} [MeasurableSpace Y]

/-- Conditional physical holding law: a Dirac mass at the state-specific dwell. -/
noncomputable def holdingLaw (m : HoldingModel Y) (y : Y) : Measure ℝ :=
  Measure.dirac (m.dwell y)

instance (m : HoldingModel Y) (y : Y) : IsProbabilityMeasure (m.holdingLaw y) := by
  unfold holdingLaw
  infer_instance

omit [MeasurableSpace Y] in
theorem holdingLaw_interval (m : HoldingModel Y) (y : Y) :
    m.holdingLaw y (Icc m.lower m.upper) = 1 := by
  simp [holdingLaw, m.dwell_lower y, m.dwell_upper y]

/-- Full physical trajectory law; time is not relabeled as an event count. -/
noncomputable def physicalLaw (m : HoldingModel Y) (μ : Measure (ℕ → Y)) :
    Measure (ℝ → Y) := μ.map (fun z t => m.pathAt z t)

theorem measurable_path (m : HoldingModel Y) (hd : Measurable m.dwell) :
    Measurable (fun z : ℕ → Y => fun t : ℝ => m.pathAt z t) :=
  Measurable.of_eval (m.measurable_at hd)

theorem physicalLaw_probability (m : HoldingModel Y) (hd : Measurable m.dwell)
    (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (m.physicalLaw μ) := by
  unfold physicalLaw
  exact (Measure.isProbabilityMeasure_map_iff (m.measurable_path hd).aemeasurable).mpr inferInstance

theorem physicalLaw_apply (m : HoldingModel Y) (hd : Measurable m.dwell)
    (μ : Measure (ℕ → Y)) {A : Set (ℝ → Y)} (hA : MeasurableSet A) :
    m.physicalLaw μ A = μ {z | (fun t => m.pathAt z t) ∈ A} :=
  Measure.map_apply (m.measurable_path hd) hA

/-- The measurable preimage, rather than a sampled-path surrogate, defines the
probability of retention through a physical horizon. -/
noncomputable def retention (m : HoldingModel Y) (μ : Measure (ℕ → Y))
    (B : Set Y) (t : ℝ) := μ {z | ∀ s ∈ Icc 0 t, m.pathAt z s ∈ B}

theorem retention_eq_tick_event (m : HoldingModel Y) (μ : Measure (ℕ → Y))
    (B : Set Y) {t : ℝ} (ht : 0 ≤ t) :
    m.retention μ B t = μ {z | ∀ n ≤ (m.clock z).count t, z n ∈ B} := by
  unfold retention
  congr 1
  ext z
  exact m.through_iff z B ht

omit [MeasurableSpace Y] in
/-- Faster arrival times require checking at least as many actual states.  This
is a pathwise perturbation/retention comparison and does not assume common clocks. -/
theorem count_le_of_arrival_le (fast slow : HoldingModel Y) (z : ℕ → Y)
    (h : ∀ n, fast.arrival z n ≤ slow.arrival z n) (t : ℝ) :
    (slow.clock z).count t ≤ (fast.clock z).count t := by
  apply Nat.find_min'
  exact ((fast.clock z).before_next t).trans_le (h _)

theorem retention_antitone_clock (fast slow : HoldingModel Y)
    (μ : Measure (ℕ → Y)) (B : Set Y) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ z n, fast.arrival z n ≤ slow.arrival z n) :
    fast.retention μ B t ≤ slow.retention μ B t := by
  rw [fast.retention_eq_tick_event μ B ht, slow.retention_eq_tick_event μ B ht]
  apply measure_mono
  intro z hz n hn
  exact hz n (hn.trans (count_le_of_arrival_le fast slow z (h z) t))

omit [MeasurableSpace Y] in
/-- A per-state holding-time discrepancy accumulates in physical arrival time.
It is not a bound on a common event-count law. -/
theorem arrival_error (m₁ m₂ : HoldingModel Y) (z : ℕ → Y) (ε : ℝ)
    (h : ∀ y, |m₁.dwell y - m₂.dwell y| ≤ ε) (n : ℕ) :
    |m₁.arrival z n - m₂.arrival z n| ≤ (n + 1 : ℝ) * ε := by
  unfold arrival
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), |m₁.dwell (z k) - m₂.dwell (z k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), ε := Finset.sum_le_sum fun k _ => h (z k)
    _ = _ := by simp

omit [MeasurableSpace Y] in
/-- At the first bad embedded state `k+1`, the actual exit time is arrival `k`.
The strict inequality accounts for a jump exactly at the physical horizon. -/
theorem first_exit_retention (m : HoldingModel Y) (z : ℕ → Y) (B : Set Y)
    (k : ℕ) (before : ∀ n ≤ k, z n ∈ B) (exits : z (k + 1) ∉ B)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ s ∈ Icc 0 t, m.pathAt z s ∈ B) ↔ t < m.arrival z k := by
  rw [m.through_iff z B ht]
  constructor
  · intro retained
    by_contra hn
    have harr : m.arrival z k ≤ t := le_of_not_gt hn
    have hcount : k + 1 ≤ (m.clock z).count t := by
      have hh := (m.clock z).count_mono harr
      simpa only [show m.arrival z k = (m.clock z).arrival k from rfl,
        ArrivalClock.count_arrival] using hh
    exact exits (retained (k + 1) hcount)
  · intro ht' n hn
    have hc : (m.clock z).count t ≤ k := Nat.find_min' ((m.clock z).unbounded t) ht'
    exact before n (hn.trans hc)

end HoldingModel
end PermanssonResearch.ContinuousTime.ExtendedClock
