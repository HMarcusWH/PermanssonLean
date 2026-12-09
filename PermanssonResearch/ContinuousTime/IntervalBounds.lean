import PermanssonResearch.ContinuousTime.PoissonWeights
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! A geometric majorant includes every omitted Taylor coefficient. -/

namespace PermanssonResearch.ContinuousTime

noncomputable def coefficient (x : ℝ) (n : ℕ) : ℝ := x ^ n / n.factorial

theorem coefficient_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ coefficient x n := by
  unfold coefficient
  positivity

theorem coefficient_succ (x : ℝ) (n : ℕ) :
    coefficient x (n+1) = coefficient x n * (x / (n+1)) := by
  simp only [coefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

theorem coefficient_majorant {x : ℝ} (hx : 0 ≤ x) (N k : ℕ) :
    coefficient x (k+(N+1)) ≤ coefficient x (N+1) * (x / (N+2)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, coefficient_succ, pow_succ, ← mul_assoc]
    apply mul_le_mul ih
    · apply div_le_div_of_nonneg_left hx (by positivity)
      push_cast
      linarith
    · positivity
    · exact mul_nonneg (coefficient_nonneg hx _) (pow_nonneg (by positivity) _)

theorem scalar_exp_bracket {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (h : x < N+2) :
    let a := ∑ k ∈ Finset.range (N+1), coefficient x k
    let tail := coefficient x (N+1) / (1 - x / (N+2))
    a ≤ Real.exp x ∧ Real.exp x ≤ a + tail := by
  dsimp only
  have hs : HasSum (coefficient x) (Real.exp x) := by
    unfold coefficient
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have ht := (summable_nat_add_iff (N+1)).mpr hs.summable
  have split := hs.summable.sum_add_tsum_nat_add (N+1)
  rw [hs.tsum_eq] at split
  have hr : x / (N+2) < 1 := (div_lt_one (by positivity)).mpr h
  have hg := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ x / (N+2)) hr).mul_left
    (coefficient x (N+1))
  have bound := hasSum_le (coefficient_majorant hx N) ht.hasSum hg
  have hpos : 0 ≤ ∑' k, coefficient x (k+(N+1)) := tsum_nonneg fun k => coefficient_nonneg hx _
  constructor
  · linarith
  · rw [div_eq_mul_inv]
    linarith

/-- Two-sided loss from truncating any uniformly bounded signed score.
    The geometric term controls the whole omitted series. -/
theorem signed_truncation {x B total : ℝ} (hx : 0 ≤ x)
    (score : ℕ → ℝ) (bound : ∀ n, |score n| ≤ B)
    (series : HasSum (fun n => coefficient x n * score n) total)
    (N : ℕ) (h : x < N+2) :
    |total - ∑ k ∈ Finset.range (N+1), coefficient x k * score k| ≤
      B * (coefficient x (N+1) / (1 - x / (N+2))) := by
  let z := x / (N+2)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z < 1 := (div_lt_one (by positivity)).mpr h
  have g := ((hasSum_geometric_of_lt_one hz hz').mul_left (coefficient x (N+1))).mul_left B
  have hs := ((summable_nat_add_iff (N+1)).mpr series.summable).hasSum
  have split := series.summable.sum_add_tsum_nat_add (N+1)
  rw [series.tsum_eq] at split
  have major (k : ℕ) :
      |coefficient x (k+(N+1)) * score (k+(N+1))| ≤ B * (coefficient x (N+1) * z^k) := by
    rw [abs_mul, abs_of_nonneg (coefficient_nonneg hx _), mul_comm B]
    exact mul_le_mul (coefficient_majorant hx N k) (bound _)
      (abs_nonneg _) (mul_nonneg (coefficient_nonneg hx _) (pow_nonneg hz _))
  have hi := hasSum_le (fun k => (le_abs_self _).trans (major k)) hs g
  have lo := hasSum_le (fun k => (neg_le_neg (major k)).trans (neg_abs_le _)) g.neg hs
  rw [div_eq_mul_inv]
  apply abs_le.mpr
  constructor <;> linarith

end PermanssonResearch.ContinuousTime
