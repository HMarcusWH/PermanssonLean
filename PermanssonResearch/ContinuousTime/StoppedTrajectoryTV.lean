import PermanssonResearch.ContinuousTime.TimedPrefixTV

namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set
open PermanssonLean.ProbabilitySupport MultipleLimit.FiniteCanonicalPath

variable {Y : Type*} [MeasurableSpace Y]

noncomputable def prefixTrajectory (r : PositiveRate) (T : ℝ) (n : ℕ)
    (q : (ℕ → ℝ) × TickHistory Y n) (s : Icc (0:ℝ) T) : Y :=
  q.2 ⟨min ((clockOf r q.1).count s) n, Finset.mem_Iic.mpr (min_le_right _ _)⟩

theorem measurable_prefixTrajectory (r : PositiveRate) (T : ℝ) (n : ℕ) :
    Measurable (prefixTrajectory (Y:=Y) r T n) := by
  apply Measurable.of_eval
  intro s
  let i := fun u => (⟨min ((clockOf r u).count s) n, Finset.mem_Iic.mpr (min_le_right _ _)⟩ : Finset.Iic n)
  have hi : Measurable i := Measurable.subtype_mk ((ArrivalClock.measurable_count.comp
    ((measurable_clockOf r).prodMk measurable_const)).min measurable_const)
  have hEval : Measurable (fun q : TickHistory Y n × Finset.Iic n => q.1 q.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact hEval.comp (measurable_snd.prodMk (hi.comp measurable_fst))

omit [MeasurableSpace Y] in
theorem timed_prefix_reads_all (r : PositiveRate) (T : ℝ) :
    timedObservation r T (prefixTrajectory (Y:=Y) r T) = fun p (s : Icc (0:ℝ) T) => visibleAt r s p := by
  funext p s
  change p.2 (min ((clockOf r p.1).count s) ((clockOf r p.1).count T)) = _
  rw [min_eq_left ((clockOf r p.1).count_mono s.2.2)]
  rfl

/-- The probability laws of the complete original real-time trajectories up to T.
The state can include action marks when both mechanisms retain their observable marks. -/
theorem stopped_trajectory_tv [Fintype Y] [MeasurableSingletonClass Y] (r : PositiveRate)
    {T e d : ℝ} (hT : 0 ≤ T) (he : e ≤ 1) (hd0 : 0 ≤ d) (hd : d ≤ 1)
    (K L : Kernel Y Y) [IsMarkovKernel K] [IsMarkovKernel L] (μ ν : ProbabilityMeasure Y)
    (hs : eventTotalVariation μ.toMeasure ν.toMeasure ≤ e) (hr : HasUniformEventTVBound K L d) :
    eventTotalVariation ((uniformSequence.prod (canonicalPathLaw K μ.toMeasure)).map
      (fun p (s : Icc (0:ℝ) T) => visibleAt r s p))
      ((uniformSequence.prod (canonicalPathLaw L ν.toMeasure)).map (fun p (s : Icc (0:ℝ) T) => visibleAt r s p)) ≤
      errorBudget (r.val*T) e d := by
  simpa only [timed_prefix_reads_all] using actual_timed_prefix_tv r hT he hd0 hd K L μ ν hs hr
    (prefixTrajectory r T) (measurable_prefixTrajectory r T)

noncomputable def stoppedLaw (r : PositiveRate) (T : ℝ) (K : Kernel Y Y) [IsMarkovKernel K]
    (μ : ProbabilityMeasure Y) : Measure (Icc (0:ℝ) T → Y) :=
  (uniformSequence.prod (canonicalPathLaw K μ.toMeasure)).map fun p (s : Icc (0:ℝ) T) => visibleAt r s p

instance (r : PositiveRate) (T : ℝ) (K : Kernel Y Y) [IsMarkovKernel K] (μ : ProbabilityMeasure Y) :
    IsProbabilityMeasure (stoppedLaw r T K μ) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval (fun s : Icc (0:ℝ) T => measurable_visibleAt r s)).aemeasurable).mpr inferInstance

/-- Independent initial and row tolerances for baseline and intervention; both evaluate
one fixed bounded timed-trajectory property at every point of the frozen domain. -/
theorem stopped_constitutive_margin [Fintype Y] [MeasurableSingletonClass Y] {S : Type*}
    (D : Set S) (r : PositiveRate) {T : ℝ} (hT : 0 ≤ T) (B J B' J' : Kernel Y Y)
    [IsMarkovKernel B] [IsMarkovKernel J] [IsMarkovKernel B'] [IsMarkovKernel J']
    (μ ν μJ νJ : S → ProbabilityMeasure Y) {e₀ eJ d₀ dJ : ℝ}
    (he₀ : e₀ ≤ 1) (heJ : eJ ≤ 1) (hd₀ : d₀ ∈ Icc (0:ℝ) 1) (hdJ : dJ ∈ Icc (0:ℝ) 1)
    (hs₀ : ∀ s ∈ D, eventTotalVariation (μ s).toMeasure (ν s).toMeasure ≤ e₀)
    (hsJ : ∀ s ∈ D, eventTotalVariation (μJ s).toMeasure (νJ s).toMeasure ≤ eJ)
    (hB : HasUniformEventTVBound B B' d₀) (hJ : HasUniformEventTVBound J J' dJ)
    (f : (Icc (0:ℝ) T → Y) → ℝ) (hf : Measurable f) (h0 : ∀ w, 0 ≤ f w) (h1 : ∀ w, f w ≤ 1)
    (gap : S → ℝ) (baseline : ∀ s ∈ D, gap s ≤ (∫ w, f w ∂stoppedLaw r T B (μ s)) - (∫ w, f w ∂stoppedLaw r T J (μJ s))) :
    ∀ s ∈ D, gap s - errorBudget (r.val*T) e₀ d₀ - errorBudget (r.val*T) eJ dJ ≤
      (∫ w, f w ∂stoppedLaw r T B' (ν s)) - (∫ w, f w ∂stoppedLaw r T J' (νJ s)) := by
  intro s hs
  have b := (Probability.bounded_score_integral_error (stoppedLaw r T B (μ s)) (stoppedLaw r T B' (ν s)) f hf h0 h1).trans
    (stopped_trajectory_tv r hT he₀ hd₀.1 hd₀.2 B B' _ _ (hs₀ s hs) hB)
  have j := (Probability.bounded_score_integral_error (stoppedLaw r T J (μJ s)) (stoppedLaw r T J' (νJ s)) f hf h0 h1).trans
    (stopped_trajectory_tv r hT heJ hdJ.1 hdJ.2 J J' _ _ (hsJ s hs) hJ)
  linarith [separate_margin b j, baseline s hs]

end PermanssonResearch.ContinuousTime
