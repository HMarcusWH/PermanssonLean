import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Pathwise projection of a locally finite, strictly ordered virtual-tick clock.
    CountLaw identifies the count distribution on the independent exponential-clock law. -/

namespace PermanssonResearch.ContinuousTime

/-- Arrival n is the time of virtual tick n+1. The initial state is at time zero. -/
structure ArrivalClock where
  arrival : ℕ → ℝ
  first_pos : 0 < arrival 0
  increasing : StrictMono arrival
  unbounded : ∀ t : ℝ, ∃ n, t < arrival n

namespace ArrivalClock

noncomputable def count (c : ArrivalClock) (t : ℝ) : ℕ := Nat.find (c.unbounded t)

theorem before_next (c : ArrivalClock) (t : ℝ) : t < c.arrival (c.count t) :=
  Nat.find_spec (c.unbounded t)

theorem arrived {c : ArrivalClock} {t : ℝ} {n : ℕ} (h : n < c.count t) :
    c.arrival n ≤ t := le_of_not_gt (Nat.find_min (c.unbounded t) h)

theorem count_mono (c : ArrivalClock) : Monotone c.count := by
  intro s t hst
  exact Nat.find_min' (c.unbounded s) (hst.trans_lt (c.before_next t))

@[simp] theorem count_zero (c : ArrivalClock) : c.count 0 = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (c.unbounded 0) c.first_pos)

@[simp] theorem count_arrival (c : ArrivalClock) (n : ℕ) :
    c.count (c.arrival n) = n + 1 := by
  apply le_antisymm
  · exact Nat.find_min' (c.unbounded _) (c.increasing (Nat.lt_succ_self n))
  · exact Nat.succ_le_of_lt (c.increasing.lt_iff_lt.mp (c.before_next (c.arrival n)))

noncomputable def eval {Y : Type*} (c : ArrivalClock) (z : ℕ → Y) (t : ℝ) : Y :=
  z (c.count t)

/-- Retention at every real time through t includes the initial state, arrivals
    at the right boundary, and virtual ticks that leave the state unchanged. -/
theorem through_iff_ticks {Y : Type*} (c : ArrivalClock) (z : ℕ → Y)
    (B : Set Y) {t : ℝ} (ht : 0 ≤ t) :
    (∀ s ∈ Set.Icc 0 t, c.eval z s ∈ B) ↔ ∀ n ≤ c.count t, z n ∈ B := by
  constructor
  · intro h n hn
    cases n with
    | zero => simpa [eval] using h 0 ⟨le_rfl, ht⟩
    | succ k =>
      have hpos := c.first_pos.le.trans (c.increasing.monotone (Nat.zero_le k))
      simpa [eval] using h (c.arrival k) ⟨hpos, arrived (Nat.lt_of_succ_le hn)⟩
  · intro h s hs
    exact h _ (c.count_mono hs.2)

end ArrivalClock
end PermanssonResearch.ContinuousTime
