import PermanssonResearch.ContinuousTime.FiniteWindowTV
import PermanssonResearch.ContinuousTime.CountLaw
import Mathlib.MeasureTheory.Integral.Prod

/-! Prefix comparison on the genuine infinite exponential clock stopped at `T`.
Calendar observations can see the individual tick times, not only their count. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open PermanssonLean.ProbabilitySupport
open PermanssonResearch.Probability MultipleLimit.FiniteCanonicalPath

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

noncomputable def timedObservation (r : PositiveRate) (T : ℝ)
    (obs : ∀ n, (ℕ → ℝ) × TickHistory Y n → Z) (p : (ℕ → ℝ) × (ℕ → Y)) : Z :=
  let n := (clockOf r p.1).count T
  obs n (p.1, Preorder.frestrictLe n p.2)

theorem measurable_timedObservation (r : PositiveRate) (T : ℝ)
    {obs : ∀ n, (ℕ → ℝ) × TickHistory Y n → Z} (hm : ∀ n, Measurable (obs n)) :
    Measurable (timedObservation r T obs) := by
  let f := fun (p : ((ℕ → ℝ) × (ℕ → Y)) × ℕ) => obs p.2 (p.1.1, Preorder.frestrictLe p.2 p.1.2)
  have hf : Measurable f := measurable_from_prod_countable_left fun n =>
    (hm n).comp (measurable_fst.prodMk ((Preorder.measurable_frestrictLe n).comp measurable_snd))
  exact hf.comp (measurable_id.prodMk ((ArrivalClock.measurable_count.comp
    ((measurable_clockOf r).prodMk (measurable_const (a := T)))).comp measurable_fst))

theorem clock_budget_integral (r : PositiveRate) {T e d : ℝ} (hT : 0 ≤ T)
    (he0 : 0 ≤ e) (he : e ≤ 1) (hd0 : 0 ≤ d) (hd : d ≤ 1) :
    (∫ u, 1-(1-e)*(1-d)^((clockOf r u).count T) ∂uniformSequence) = errorBudget (r.val*T) e d := by
  let N := fun u => (clockOf r u).count T
  let g := fun n : ℕ => 1-(1-e)*(1-d)^n
  have hm : Measurable N := ArrivalClock.measurable_count.comp ((measurable_clockOf r).prodMk measurable_const)
  have hg : Measurable g := measurable_of_countable g
  have hg0 (n : ℕ) : 0 ≤ g n := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (show 1-e ≤ 1 by linarith) (pow_nonneg (sub_nonneg.mpr hd) _)).trans (by simpa using pow_le_one₀ (sub_nonneg.mpr hd) (show 1-d ≤ 1 by linarith) (n := _)))
  have hg1 (n : ℕ) : g n ≤ 1 := sub_le_self _ (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
  let : IsProbabilityMeasure (uniformSequence.map N) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi : Integrable g (uniformSequence.map N) := Integrable.of_bound hg.aestronglyMeasurable 1
    (ae_of_all _ fun n => by simpa [abs_of_nonneg (hg0 n)] using hg1 n)
  change (∫ u, g (N u) ∂uniformSequence) = _
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, integral_countable hi]
  have atom (n : ℕ) : (uniformSequence.map N).real {n} = weight (r.val*T) n := by
    rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton _)]
    change (uniformSequence {u | (clockOf r u).count T = n}).toReal = _
    rw [poisson_count_atom r n hT,
      ENNReal.toReal_ofReal (weight_nonneg (mul_nonneg r.pos.le hT) n)]
  simp_rw [atom, smul_eq_mul]
  have hs := (poissonWeights_sum (r.val*T)).sub (poisson_common_mass (r.val*T) e d)
  simpa [g, errorBudget, mul_sub] using hs.tsum_eq

set_option maxHeartbeats 1000000 in
theorem actual_timed_prefix_tv [Fintype Y] [MeasurableSingletonClass Y] (r : PositiveRate)
    {T e d : ℝ} (hT : 0 ≤ T) (he : e ≤ 1) (hd0 : 0 ≤ d) (hd : d ≤ 1)
    (K L : Kernel Y Y) [IsMarkovKernel K] [IsMarkovKernel L] (μ ν : ProbabilityMeasure Y)
    (hs : eventTotalVariation μ.toMeasure ν.toMeasure ≤ e) (hr : HasUniformEventTVBound K L d)
    (obs : ∀ n, (ℕ → ℝ) × TickHistory Y n → Z) (hm : ∀ n, Measurable (obs n)) :
    eventTotalVariation ((uniformSequence.prod (canonicalPathLaw K μ.toMeasure)).map (timedObservation r T obs))
      ((uniformSequence.prod (canonicalPathLaw L ν.toMeasure)).map (timedObservation r T obs)) ≤
      errorBudget (r.val*T) e d := by
  let P := canonicalPathLaw K μ.toMeasure
  let Q := canonicalPathLaw L ν.toMeasure
  let N := fun u => (clockOf r u).count T
  let g := fun u => 1-(1-e)*(1-d)^(N u)
  have he0 := (eventTotalVariation_nonneg μ.toMeasure ν.toMeasure).trans hs
  have hN : Measurable N := ArrivalClock.measurable_count.comp ((measurable_clockOf r).prodMk measurable_const)
  have hg : Measurable g := (measurable_of_countable (fun n : ℕ => 1-(1-e)*(1-d)^n)).comp hN
  have hgI : Integrable g uniformSequence := Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun u => by
    have hb : (1-e)*(1-d)^N u ≤ 1 := (mul_le_mul_of_nonneg_right (show 1-e ≤ 1 by linarith) (pow_nonneg (sub_nonneg.mpr hd) _)).trans (by simpa using pow_le_one₀ (sub_nonneg.mpr hd) (show 1-d ≤ 1 by linarith) (n := _))
    have hp : 0 ≤ (1-e)*(1-d)^N u := mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    change ‖1-(1-e)*(1-d)^N u‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith)
  unfold eventTotalVariation
  apply csSup_le (eventTVCandidates_nonempty _ _)
  rintro a ⟨E,hE,rfl⟩
  let A := timedObservation r T obs ⁻¹' E
  have hA : MeasurableSet A := measurable_timedObservation r T hm hE
  let F := fun (M : Measure (ℕ → Y)) (u : ℕ → ℝ) => M.real (Prod.mk u ⁻¹' A)
  have hint (M : Measure (ℕ → Y)) [IsProbabilityMeasure M] : Integrable (F M) uniformSequence := by
    exact Integrable.of_bound (measurable_measure_prodMk_left hA).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun u => by simp [F, abs_of_nonneg measureReal_nonneg])
  have eval (M : Measure (ℕ → Y)) [IsProbabilityMeasure M] :
      ((uniformSequence.prod M).map (timedObservation r T obs)).real E = ∫ u, F M u ∂uniformSequence := by
    rw [map_measureReal_apply (measurable_timedObservation r T hm) hE, measureReal_def, Measure.prod_apply hA,
      ← integral_toReal (measurable_measure_prodMk_left hA).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
    rfl
  rw [eval, eval, ← integral_sub (hint P) (hint Q), ← clock_budget_integral r hT he0 he hd0 hd]
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono ((hint P).sub (hint Q)).abs hgI
  intro u
  let n := N u
  let E' := (fun z : TickHistory Y n => obs n (u,z)) ⁻¹' E
  have hE' : MeasurableSet E' := ((hm n).comp measurable_prodMk_left) hE
  have H := (abs_measureReal_sub_le_eventTotalVariation ((canonicalPathLaw K μ.toMeasure).map (Preorder.frestrictLe n))
    ((canonicalPathLaw L ν.toMeasure).map (Preorder.frestrictLe n)) hE').trans (mixed_tick_tv K L μ ν he hd hs hr n)
  rw [map_measureReal_apply (Preorder.measurable_frestrictLe n) hE', map_measureReal_apply (Preorder.measurable_frestrictLe n) hE'] at H
  exact H

end PermanssonResearch.ContinuousTime
