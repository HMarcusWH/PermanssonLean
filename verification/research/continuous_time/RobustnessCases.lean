import PermanssonResearch.ContinuousTime.RobustnessFixture
import PermanssonResearch.ContinuousTime.DiscountedOutput
import PermanssonResearch.ContinuousTime.StoppedTrajectoryTV
import PermanssonResearch.ContinuousTime.Persistence

open MeasureTheory ProbabilityTheory Set PermanssonResearch.ContinuousTime

example (e d : ℝ) : errorBudget 0 e d = e := by simp [errorBudget]
example (x : ℝ) : errorBudget x 0 0 = 0 := by simp [errorBudget]
example {e₀ eJ : ℝ} (h₀ : 0 < e₀) (hJ : 0 < eJ) :
    errorBudget 0 e₀ 0 < errorBudget 0 e₀ 0 + errorBudget 0 eJ 0 ∧
    errorBudget 0 eJ 0 < errorBudget 0 e₀ 0 + errorBudget 0 eJ 0 := by simp [errorBudget, h₀, hJ]

-- A changed rate already changes the measurable event of observing no virtual tick.
example (r s : PositiveRate) (hne : r.val ≠ s.val) {t : ℝ} (ht : 0 < t) :
    (countLaw (r.val*t)).real {0} ≠ (countLaw (s.val*t)).real {0} := by
  simp only [measureReal_def, countLaw_atom, weight, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ne_eq, Real.exp_eq_exp, neg_inj]
  exact fun h => hne (mul_right_cancel₀ ht.ne' h)

-- A probability-normalized unit score is exactly one at all discount rates.
example (γ : PositiveRate) : discounted γ (fun _ => 1) = 1 := discounted_one γ
-- Finite retention has positive mass for nonzero leak and arbitrarily large finite T.
example {x : ℝ} (hx : 0 < x) : 0 < 1-errorBudget x 0 (1/2) ∧ 1-errorBudget x 0 (1/2) < 1 := by
  simpa [errorBudget, Real.exp_lt_one_iff, hx] using Real.exp_pos (-(x * (2:ℝ)⁻¹))

#print axioms PermanssonResearch.ContinuousTime.mixed_tick_tv
#print axioms PermanssonResearch.ContinuousTime.canonical_window_tv
#print axioms PermanssonResearch.ContinuousTime.actual_timed_prefix_tv
#print axioms PermanssonResearch.ContinuousTime.stopped_trajectory_tv
#print axioms PermanssonResearch.ContinuousTime.stopped_constitutive_margin
#print axioms PermanssonResearch.ContinuousTime.discounted_common_clock
#print axioms PermanssonResearch.ContinuousTime.RobustnessFixture.sharp_calendar_leak
#print axioms PermanssonResearch.ContinuousTime.RobustnessFixture.sharp_actual_leak
#print axioms PermanssonResearch.ContinuousTime.RobustnessFixture.same_visible_opposite_marks
#print axioms PermanssonResearch.ContinuousTime.never_exit_law
