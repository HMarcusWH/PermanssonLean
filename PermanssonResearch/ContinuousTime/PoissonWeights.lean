import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PermanssonResearch.ContinuousTime

noncomputable def weight (x : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-x) * (x ^ n / n.factorial)

theorem poissonWeights_sum (x : ℝ) : HasSum (weight x) 1 := by
  unfold weight
  simpa [← Real.exp_eq_exp_ℝ, ← Real.exp_add] using
    (NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp (-x))

theorem weight_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ weight x n := by
  unfold weight
  positivity

theorem poisson_generating (x z : ℝ) :
    HasSum (fun n => weight x n * z ^ n) (Real.exp (x * (z - 1))) := by
  have H := (NormedSpace.expSeries_div_hasSum_exp (x * z)).mul_left (Real.exp (-x))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at H
  convert H using 1
  · funext n
    simp [weight, mul_pow]
    ring
  · congr 1
    ring

/-- Average the conditional retained common mass over the clock count.
    Applying this identity to a path law requires a conditional coupling. -/
theorem poisson_common_mass (x e d : ℝ) :
    HasSum (fun n => weight x n * ((1 - e) * (1 - d) ^ n))
      ((1 - e) * Real.exp (-(x * d))) := by
  convert (poisson_generating x (1 - d)).mul_left (1 - e) using 1
  · funext n
    ring
  · congr 2
    ring

end PermanssonResearch.ContinuousTime
