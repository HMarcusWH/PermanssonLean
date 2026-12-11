import PermanssonResearch.ContinuousTime.ClockEvaluation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# State-dependent positive holding times

This is a deterministic-holding semi-Markov slice.  The embedded state sequence may be
random; its physical holding time is a declared function of the current state.  A
strictly positive uniform lower bound proves nonexplosion.  No exponential/common
Poisson clock, diffusion, or ODE solver is asserted.
-/

namespace PermanssonResearch.ContinuousTime.ExtendedClock

open Set MeasureTheory

variable {Y : Type*}

/-- The two bounds are on physical holding times, not sampled tick frequencies. -/
structure HoldingModel (Y : Type*) where
  dwell : Y → ℝ
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  dwell_lower : ∀ y, lower ≤ dwell y
  dwell_upper : ∀ y, dwell y ≤ upper

namespace HoldingModel

def arrival (m : HoldingModel Y) (z : ℕ → Y) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), m.dwell (z k)

theorem arrival_lower (m : HoldingModel Y) (z : ℕ → Y) (n : ℕ) :
    (n + 1 : ℝ) * m.lower ≤ m.arrival z n := by
  calc
    (n + 1 : ℝ) * m.lower = ∑ _k ∈ Finset.range (n + 1), m.lower := by simp
    _ ≤ _ := Finset.sum_le_sum fun k _ => m.dwell_lower (z k)

theorem arrival_upper (m : HoldingModel Y) (z : ℕ → Y) (n : ℕ) :
    m.arrival z n ≤ (n + 1 : ℝ) * m.upper := by
  calc
    _ ≤ ∑ _k ∈ Finset.range (n + 1), m.upper :=
      Finset.sum_le_sum fun k _ => m.dwell_upper (z k)
    _ = _ := by simp

theorem arrival_increasing (m : HoldingModel Y) (z : ℕ → Y) :
    StrictMono (m.arrival z) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hp := m.lower_pos.trans_le (m.dwell_lower (z (n + 1)))
  simp only [arrival, Finset.sum_range_succ _ (n + 1)]
  linarith

/-- An infinite list of sampled states alone is insufficient: this uses the positive
physical dwell lower bound to rule out infinitely many jumps before a finite time. -/
theorem nonexplosion (m : HoldingModel Y) (z : ℕ → Y) (t : ℝ) :
    ∃ n, t < m.arrival z n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / m.lower)
  have hmul : t < (n : ℝ) * m.lower := (div_lt_iff₀ m.lower_pos).mp hn
  refine ⟨n, lt_of_lt_of_le ?_ (m.arrival_lower z n)⟩
  nlinarith [m.lower_pos]

noncomputable def clock (m : HoldingModel Y) (z : ℕ → Y) : ArrivalClock where
  arrival := m.arrival z
  first_pos := by simpa [arrival] using m.lower_pos.trans_le (m.dwell_lower (z 0))
  increasing := m.arrival_increasing z
  unbounded := m.nonexplosion z

noncomputable def pathAt (m : HoldingModel Y) (z : ℕ → Y) (t : ℝ) : Y :=
  (m.clock z).eval z t

/-- Retention is through every real time, including a jump at the right boundary. -/
theorem through_iff (m : HoldingModel Y) (z : ℕ → Y) (B : Set Y)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ s ∈ Icc 0 t, m.pathAt z s ∈ B) ↔
      ∀ n ≤ (m.clock z).count t, z n ∈ B :=
  (m.clock z).through_iff_ticks z B ht

@[simp] theorem at_zero (m : HoldingModel Y) (z : ℕ → Y) : m.pathAt z 0 = z 0 := by
  simp [pathAt, ArrivalClock.eval]

@[simp] theorem at_arrival (m : HoldingModel Y) (z : ℕ → Y) (n : ℕ) :
    m.pathAt z (m.arrival z n) = z (n + 1) := by
  change z ((m.clock z).count ((m.clock z).arrival n)) = _
  rw [ArrivalClock.count_arrival]

/-- Changing the holding function changes the physical arrival law, even when the
embedded state sequence is unchanged. -/
theorem first_arrival_distinguishes (m₁ m₂ : HoldingModel Y) (z : ℕ → Y)
    (h : m₁.dwell (z 0) ≠ m₂.dwell (z 0)) :
    m₁.arrival z 0 ≠ m₂.arrival z 0 := by
  simpa [arrival] using h

variable [MeasurableSpace Y]

theorem measurable_arrival (m : HoldingModel Y) (hd : Measurable m.dwell) (n : ℕ) :
    Measurable (fun z : ℕ → Y => m.arrival z n) := by
  unfold arrival
  exact Finset.measurable_sum _ fun k _ => hd.comp (measurable_pi_apply k)

theorem measurable_clock (m : HoldingModel Y) (hd : Measurable m.dwell) :
    Measurable m.clock := by
  apply measurable_comap_iff.mpr
  exact Measurable.of_eval (m.measurable_arrival hd)

theorem measurable_at (m : HoldingModel Y) (hd : Measurable m.dwell) (t : ℝ) :
    Measurable (fun z : ℕ → Y => m.pathAt z t) :=
  ArrivalClock.measurable_eval.comp
    (((m.measurable_clock hd).prodMk measurable_const).prodMk measurable_id)

theorem measurable_through (m : HoldingModel Y) (hd : Measurable m.dwell)
    {B : Set Y} (hB : MeasurableSet B) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet {z : ℕ → Y | ∀ s ∈ Icc 0 t, m.pathAt z s ∈ B} := by
  have heq : {z : ℕ → Y | ∀ s ∈ Icc 0 t, m.pathAt z s ∈ B} =
      {z | ∀ n, n ≤ (m.clock z).count t → z n ∈ B} := by
    ext z
    exact m.through_iff z B ht
  rw [heq, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  have hc : Measurable (fun z : ℕ → Y => (m.clock z).count t) :=
    ArrivalClock.measurable_count.comp ((m.measurable_clock hd).prodMk measurable_const)
  convert (measurableSet_le (measurable_const (a := n)) hc).compl.union
    ((measurable_pi_apply n) hB) using 1
  ext z
  simp [imp_iff_not_or]

end HoldingModel
end PermanssonResearch.ContinuousTime.ExtendedClock
