import PermanssonResearch.ContinuousTime.PoissonWeights
import Mathlib.Tactic

/-! Conditional common-clock transport for bounded scores at a fixed comparison
    horizon. The two count-conditioned score sequences must refer to the same
    observation. The path-space coupling supplying their bounds is external. -/

namespace PermanssonResearch.ContinuousTime

noncomputable def errorBudget (x e d : ℝ) : ℝ :=
  1 - (1 - e) * Real.exp (-(x * d))

theorem conditional_clock_transport {x e d a b : ℝ} (hx : 0 ≤ x)
    {baseline comparison : ℕ → ℝ}
    (ha : HasSum (fun n => weight x n * baseline n) a)
    (hb : HasSum (fun n => weight x n * comparison n) b)
    (same : ∀ n, |baseline n - comparison n| ≤ 1 - (1 - e) * (1 - d)^n) :
    |a - b| ≤ errorBudget x e d := by
  have H := (poissonWeights_sum x).sub (poisson_common_mass x e d)
  have fwd := ha.sub hb
  have rev := hb.sub ha
  have fw := hasSum_le (fun n => by
    have hh := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (same n)) (weight_nonneg hx n)
    simpa [mul_sub] using hh) fwd H
  have rv := hasSum_le (fun n => by
    have h' : comparison n - baseline n ≤ 1 - (1-e) * (1-d)^n := by
      have := (abs_le.mp (same n)).1
      linarith
    simpa [mul_sub] using mul_le_mul_of_nonneg_left h' (weight_nonneg hx n)) rev H
  unfold errorBudget
  exact abs_le.mpr ⟨by linarith [rv], fw⟩

theorem separate_margin {x e₀ d₀ eJ dJ b j b' j' : ℝ}
    (hb : |b-b'| ≤ errorBudget x e₀ d₀) (hj : |j-j'| ≤ errorBudget x eJ dJ) :
    (b-j) - errorBudget x e₀ d₀ - errorBudget x eJ dJ ≤ b'-j' := by
  have h₀ := (abs_le.mp hb).2
  have hJ := (abs_le.mp hj).1
  linarith

end PermanssonResearch.ContinuousTime
