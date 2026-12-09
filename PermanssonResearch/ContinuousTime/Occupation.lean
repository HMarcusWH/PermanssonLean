import PermanssonResearch.ContinuousTime.UniformizedSemigroup
import PermanssonResearch.ContinuousTime.ClockPathLaw

namespace PermanssonResearch.ContinuousTime

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row-vector stationarity of a skeleton is the generator balance equation. -/
theorem stationary_iff_balance (p : Matrix Unit ι ℝ) (K : Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r) :
    p * K = p ↔ p * generator K r = 0 := by
  simp [generator, Matrix.mul_sub, Matrix.mul_smul, hr.ne', sub_eq_zero]

theorem stationary_powers (p : Matrix Unit ι ℝ) (K : Matrix ι ι ℝ) (h : p * K = p)
    (n : ℕ) : p * K ^ n = p := by
  induction n with
  | zero => simp
  | succ n ih => rwa [pow_succ, ← Matrix.mul_assoc, ih]

theorem stationary_transition (p : Matrix Unit ι ℝ) (K : Matrix ι ι ℝ)
    (h : p * K = p) (x : ℝ) : p * transition K x = p := by
  ext i j
  have H := hasSum_sum (s := Finset.univ) fun k _ => (entry_series K x k j).mul_left (p i k)
  change ∑ k, p i k * transition K x k j = _
  apply H.unique
  have Eq (n : ℕ) : (∑ k, p i k * (weight x n * (K ^ n) k j)) = weight x n * p i j := by
    calc
      _ = weight x n * (p * K ^ n) i j := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [stationary_powers p K h n]
  simpa only [Eq, one_mul] using (poissonWeights_sum x).mul_right (p i j)

namespace ArrivalClock

def start (c : ArrivalClock) : ℕ → ℝ
  | 0 => 0
  | n+1 => c.arrival n

def duration (c : ArrivalClock) (k : ℕ) := c.start (k+1) - c.start k

theorem duration_nonneg (c : ArrivalClock) (k : ℕ) : 0 ≤ c.duration k := by
  cases k with
  | zero => simpa [duration, start] using c.first_pos.le
  | succ k => simpa [duration, start] using c.increasing.monotone (Nat.le_succ k)

theorem duration_sum (c : ArrivalClock) (n : ℕ) :
    ∑ k ∈ Finset.range n, c.duration k = c.start n := by
  induction n with
  | zero => simp [start]
  | succ n ih => rw [Finset.sum_range_succ, ih, duration]; ring

/-- Elapsed score along a realised clock, including the final incomplete holding interval. -/
noncomputable def elapsedScore {Y : Type*} (c : ArrivalClock) (z : ℕ → Y)
    (score : Y → ℝ) (t : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (c.count t), c.duration k * score (z k)) +
  (t - c.start (c.count t)) * score (c.eval z t)

theorem elapsedScore_one {Y : Type*} (c : ArrivalClock) (z : ℕ → Y) (t : ℝ) :
    c.elapsedScore z (fun _ => 1) t = t := by
  simp [elapsedScore, c.duration_sum]

end ArrivalClock
end PermanssonResearch.ContinuousTime
