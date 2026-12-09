import PermanssonResearch.ContinuousTime.WindowPerturbation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A normalized real-time discounted score is the expectation at an independent
exponential horizon. Its total weight is one. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory Set

noncomputable def discounted (γ : PositiveRate) (f : ℝ → ℝ) : ℝ :=
  ∫ u, f (waitTime γ u) ∂uniform01

theorem discounted_one (γ : PositiveRate) : discounted γ (fun _ => 1) = 1 := by
  simp [discounted]

/-- Laplace integral for the actual exponential-time construction. -/
theorem discount_laplace (γ : PositiveRate) {s : ℝ} (hs : 0 ≤ s) :
    discounted γ (fun t => Real.exp (-(s*t))) = γ.val/(γ.val+s) := by
  let a := s/γ.val
  have ha : 0 ≤ a := div_nonneg hs γ.pos.le
  have hrep : (fun u => Real.exp (-(s * waitTime γ u))) =ᵐ[uniform01] fun u => u ^ a := by
    filter_upwards [show ∀ᵐ u ∂uniform01, u ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.rpow_def_of_pos hu.1]
    congr 1
    dsimp [waitTime, a]
    ring
  rw [discounted, integral_congr_ae hrep, uniform01, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (show -1 < a by linarith))]
  rw [Real.one_rpow, Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]
  dsimp [a]
  have hsum : γ.val+s ≠ 0 := (by linarith [γ.pos] : 0 < γ.val+s).ne'
  have hdiv : s/γ.val+1 ≠ 0 := (by linarith [div_nonneg hs γ.pos.le] : 0 < s/γ.val+1).ne'
  apply (div_eq_div_iff hdiv hsum).mpr
  field_simp [γ.pos.ne']
  ring

theorem discounted_common_clock (γ r : PositiveRate) {e d : ℝ} (hd : 0 ≤ d)
    (f g : ℝ → ℝ) (hf : Integrable (fun u => f (waitTime γ u)) uniform01)
    (hg : Integrable (fun u => g (waitTime γ u)) uniform01)
    (h : ∀ t, 0 ≤ t → |f t - g t| ≤ errorBudget (r.val*t) e d) :
    |discounted γ f - discounted γ g| ≤ 1 - (1-e)*γ.val/(γ.val+r.val*d) := by
  let v := fun u => Real.exp (-((r.val*d)*waitTime γ u))
  have hv : Measurable v := by dsimp [v, waitTime]; fun_prop
  have hpos : ∀ᵐ u ∂uniform01, 0 ≤ waitTime γ u :=
    (show ∀ᵐ u ∂uniform01, u ∈ Ioo (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioo).mono fun u hu => (wait_positive γ hu).le
  have hvi : Integrable v uniform01 := Integrable.of_bound hv.aestronglyMeasurable 1 (hpos.mono fun u hu => by
    simp only [v, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg r.pos.le hd) hu))
  have hi : Integrable (fun u => 1-(1-e)*v u) uniform01 := (integrable_const 1).sub (hvi.const_mul _)
  unfold discounted
  rw [← integral_sub hf hg]
  apply le_trans abs_integral_le_integral_abs
  calc
    _ ≤ ∫ u, 1-(1-e)*v u ∂uniform01 := by
      apply integral_mono_ae (hf.sub hg).abs hi
      filter_upwards [hpos] with u hu
      simpa only [errorBudget, v, mul_right_comm r.val (waitTime γ u) d, Pi.sub_apply] using h (waitTime γ u) hu
    _ = _ := by
      rw [integral_sub (integrable_const 1) (hvi.const_mul _), integral_const_mul]
      have H := discount_laplace γ (mul_nonneg r.pos.le hd)
      change (∫ u, v u ∂uniform01) = _ at H
      rw [H]
      simp [mul_div_assoc]

end PermanssonResearch.ContinuousTime
