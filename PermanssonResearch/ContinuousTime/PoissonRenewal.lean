import PermanssonResearch.ContinuousTime.ActualClockPath
import PermanssonResearch.ContinuousTime.PoissonWeights
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace PermanssonResearch.ContinuousTime
open MeasureTheory Set Real
open scoped ENNReal Interval

/-- Integrating the renewal term against the first independent uniform mark
    raises the Poisson order by one. The lower limit corresponds to a first
    exponential wait exactly equal to the time remaining. -/
theorem poisson_renewal_integral {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∫ u in Real.exp (-x)..1, weight (x + Real.log u) n = weight x (n+1) := by
  let lo := Real.exp (-x)
  have hlo : 0 < lo := Real.exp_pos _
  have hlo' : lo ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  let F (u : ℝ) := Real.exp (-x) * ((x + Real.log u) ^ (n+1) / (n+1).factorial)
  have hd {u : ℝ} (hu : 0 < u) : HasDerivAt F (weight (x+Real.log u) n) u := by
    have hh := ((((Real.hasDerivAt_log hu.ne').const_add x).pow (n+1)).div_const
      ((n+1).factorial : ℝ)).const_mul (Real.exp (-x))
    convert hh using 1
    unfold weight
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log u), Real.exp_log hu]
    simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  have hc : ContinuousOn (fun u => weight (x + Real.log u) n) (Icc lo 1) := by
    have hlog := Real.continuousOn_log.mono (show Icc lo 1 ⊆ {0}ᶜ from
      fun u hu => (hlo.trans_le hu.1).ne')
    unfold weight
    fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := lo) (b := 1) (fun u hu => hd (hlo.trans_le ((uIcc_of_le hlo') ▸ hu).1))
    (ContinuousOn.intervalIntegrable (by simpa [uIcc_of_le hlo'] using hc))
  convert H using 1
  simp [F, lo, weight]

theorem uniform_wait_renewal (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (∫⁻ u, if waitTime r u ≤ t then ENNReal.ofReal (weight (r.val*(t-waitTime r u)) n)
      else 0 ∂uniform01) = ENNReal.ofReal (weight (r.val*t) (n+1)) := by
  let x := r.val*t
  let lo := Real.exp (-x)
  have hx : 0 ≤ x := mul_nonneg r.pos.le ht
  have hlo : 0 < lo := Real.exp_pos _
  have hlo1 : lo ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  let f (u : ℝ) := weight (x + Real.log u) n
  have hc : ContinuousOn f (Icc lo 1) := by
    have hh := Real.continuousOn_log.mono (show Icc lo 1 ⊆ {0}ᶜ from
      fun u hu => (hlo.trans_le hu.1).ne')
    unfold f weight
    fun_prop
  have hset : Ici lo ∩ Ioo (0:ℝ) 1 = Ico lo 1 := by ext u; simp; grind
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc lo 1)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    apply weight_nonneg
    have hh := Real.log_le_log hlo hu.1.le
    simpa [lo] using (show 0 ≤ x + Real.log u by rw [Real.log_exp] at hh; linarith)
  calc
    _ = ∫⁻ u in Ioo 0 1, (Ici lo).indicator (fun z => ENNReal.ofReal (f z)) u := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have cond : waitTime r u ≤ t ↔ lo ≤ u := by
        rw [waitTime, div_le_iff₀ r.pos]
        change -Real.log u ≤ t*r.val ↔ Real.exp (-x) ≤ u
        rw [← Real.le_log_iff_exp_le hu.1]
        dsimp [x]
        constructor <;> intro H <;> linarith [mul_comm t r.val]
      have arg : r.val*(t-waitTime r u) = x + Real.log u := by
        unfold waitTime x
        field_simp [r.pos.ne']; ring
      by_cases hw : waitTime r u ≤ t
      · simp [hw, Set.indicator, cond.mp hw, f, arg]
      · simp [hw, Set.indicator, show ¬lo ≤ u from fun hh => hw (cond.mpr hh)]
    _ = ∫⁻ u in Ioc lo 1, ENNReal.ofReal (f u) := by
      rw [setLIntegral_indicator measurableSet_Ici, hset, Measure.restrict_congr_set Ico_ae_eq_Ioc]
    _ = ENNReal.ofReal (∫ u in lo..1, f u) := by
      rw [intervalIntegral.integral_of_le hlo1]
      apply (ofReal_integral_eq_lintegral_ofReal _ hpos).symm
      exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    _ = _ := congrArg ENNReal.ofReal (poisson_renewal_integral hx n)

end PermanssonResearch.ContinuousTime
