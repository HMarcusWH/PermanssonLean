import PermanssonResearch.ContinuousTime.FiniteGenerator
import PermanssonResearch.ContinuousTime.PoissonWeights
import Mathlib.Analysis.Matrix.Normed

/-! Marginal finite-state uniformization. Time enters through x = rate * time. -/

namespace PermanssonResearch.ContinuousTime

set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def transition (K : Matrix ι ι ℝ) (x : ℝ) : Matrix ι ι ℝ :=
  Real.exp (-x) • NormedSpace.exp (x • K)

theorem transition_zero (K : Matrix ι ι ℝ) : transition K 0 = 1 := by
  simp [transition]

theorem poissonized_semigroup (K : Matrix ι ι ℝ) (s t : ℝ) :
    transition K (s + t) = transition K s * transition K t := by
  have hc : Commute (s • K) (t • K) := ((Commute.refl K).smul_left s).smul_right t
  simp [transition, add_smul, Real.exp_add, smul_smul]
  exact NormedSpace.exp_add_of_commute hc

theorem transition_series (K : Matrix ι ι ℝ) (x : ℝ) :
    HasSum (fun n => weight x n • K ^ n) (transition K x) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (x • K)).const_smul (Real.exp (-x))
  simpa [transition, weight, smul_pow, smul_smul, div_eq_mul_inv,
    mul_comm, mul_assoc, mul_left_comm] using h

theorem entry_series (K : Matrix ι ι ℝ) (x : ℝ) (i j : ι) :
    HasSum (fun n => weight x n * (K ^ n) i j) (transition K x i j) :=
  Pi.hasSum.mp (Pi.hasSum.mp (transition_series K x) i) j

theorem poissonized_stochastic {K : Matrix ι ι ℝ} (hK : Stochastic K) {x : ℝ}
    (hx : 0 ≤ x) : Stochastic (transition K x) := by
  constructor
  · intro i j
    rw [← (entry_series K x i j).tsum_eq]
    exact tsum_nonneg fun n => mul_nonneg (weight_nonneg hx n) ((hK.pow n).nonneg i j)
  · intro i
    have hh := hasSum_sum (s := Finset.univ) fun j _ => entry_series K x i j
    simp only [← Finset.mul_sum, (hK.pow _).row, mul_one] at hh
    exact hh.unique (poissonWeights_sum x)

end PermanssonResearch.ContinuousTime
