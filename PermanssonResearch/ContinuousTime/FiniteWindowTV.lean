import PermanssonResearch.ContinuousTime.WindowPerturbation

/-! Primitive initial and one-tick TV bounds on finite actual canonical histories. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open PermanssonLean.ProbabilitySupport
open PermanssonResearch.Probability
open MultipleLimit.FiniteCanonicalPath

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
variable {Z : Type*} [MeasurableSpace Z]

abbrev TickHistory (Y : Type*) (n : ℕ) := Finset.Iic n → Y

theorem mixed_tick_prefix (K : Kernel Y Y) [IsMarkovKernel K]
    (μ : ProbabilityMeasure Y) (n : ℕ) :
    (canonicalPathLaw K μ.toMeasure).map (Preorder.frestrictLe n) =
      ∑ y, μ.toMeasure {y} • finitePrefixLaw K y n := by
  classical
  ext1 E hE
  rw [Measure.map_apply (Preorder.measurable_frestrictLe n) hE,
    canonicalPathLaw_event_initial_mixture K μ _ ((Preorder.measurable_frestrictLe n) hE)]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [← canonicalPathLaw_prefix_dirac K y n, Measure.map_apply (Preorder.measurable_frestrictLe n) hE]

/-- The sublaw couples *complete* prefixes, retaining `(1-e)(1-d)^n` mass. -/
theorem mixed_tick_tv (K L : Kernel Y Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (μ ν : ProbabilityMeasure Y) {e d : ℝ} (he : e ≤ 1) (hd : d ≤ 1)
    (hstart : eventTotalVariation μ.toMeasure ν.toMeasure ≤ e)
    (hrows : HasUniformEventTVBound K L d) (n : ℕ) :
    eventTotalVariation ((canonicalPathLaw K μ.toMeasure).map (Preorder.frestrictLe n))
      ((canonicalPathLaw L ν.toMeasure).map (Preorder.frestrictLe n)) ≤ 1 - (1-e)*(1-d)^n := by
  classical
  let A := Kernel.const Unit μ.toMeasure
  let B := Kernel.const Unit ν.toMeasure
  let ξ := commonPartKernel A B ()
  let C := ∑ y, ξ {y} • commonFinitePrefixLaw K L y n
  have hξμ : ξ ≤ μ.toMeasure := commonPartKernel_le_left A B ()
  have hξν : ξ ≤ ν.toMeasure := commonPartKernel_le_right A B ()
  have mξ : ENNReal.ofReal (1-e) ≤ ξ univ := by
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact one_sub_le_commonPartKernel_real_univ_of_uniformTV A B (fun _ => hstart) ()
  have lower (D : Kernel Y Y) [IsMarkovKernel D] (ρ : ProbabilityMeasure Y) (hs : ξ ≤ ρ.toMeasure)
      (hc : ∀ y, commonFinitePrefixLaw K L y n ≤ finitePrefixLaw D y n) :
      C ≤ (canonicalPathLaw D ρ.toMeasure).map (Preorder.frestrictLe n) := by
    rw [mixed_tick_prefix]
    apply Measure.le_iff.mpr
    intro E _
    simp only [C, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun y _ => mul_le_mul' (hs {y}) (hc y E)
  have cK := lower K μ hξμ (fun y => commonFinitePrefixLaw_le_left K L y n)
  have cL := lower L ν hξν (fun y => commonFinitePrefixLaw_le_right K L y n)
  let : IsProbabilityMeasure ((canonicalPathLaw K μ.toMeasure).map (Preorder.frestrictLe n)) :=
    (Measure.isProbabilityMeasure_map_iff (Preorder.measurable_frestrictLe n).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((canonicalPathLaw L ν.toMeasure).map (Preorder.frestrictLe n)) :=
    (Measure.isProbabilityMeasure_map_iff (Preorder.measurable_frestrictLe n).aemeasurable).mpr inferInstance
  let : IsFiniteMeasure C := isFiniteMeasure_of_le _ cK
  have mass : ENNReal.ofReal ((1-e)*(1-d)^n) ≤ C univ := by
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr he), ENNReal.ofReal_pow (sub_nonneg.mpr hd)]
    calc
      _ ≤ ξ univ * ENNReal.ofReal (1-d)^n := mul_le_mul_of_nonneg_right mξ bot_le
      _ = ∑ y : Y, ξ {y} * ENNReal.ofReal (1-d)^n := by rw [← Finset.sum_mul]; simp
      _ ≤ _ := by
        simp only [C, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
        exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (commonFinitePrefixLaw_univ_ge_pow K L hrows y n) bot_le
  exact (eventTotalVariation_le_one_sub_commonMass cK cL).trans
    (sub_le_sub_left ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp mass) 1)

/-- Pushforward comparison on a single common-rate calendar. `obs` may inspect the entire
marked history (by taking Y to carry the marks) and the uniform calendar coordinates. -/
theorem canonical_window_tv (K L : Kernel Y Y) [IsMarkovKernel K] [IsMarkovKernel L]
    (μ ν : ProbabilityMeasure Y) {e d x : ℝ} (hx : 0 ≤ x) (he : e ≤ 1) (hd : d ≤ 1)
    (hstart : eventTotalVariation μ.toMeasure ν.toMeasure ≤ e) (hrows : HasUniformEventTVBound K L d)
    (obs : ∀ n, TickHistory Y n × (ℕ → ℝ) → Z) (hm : ∀ n, Measurable (obs n)) :
    eventTotalVariation
      ((windowLaw x (canonicalPathLaw K μ.toMeasure)).map (windowObservation (fun n => Preorder.frestrictLe n) obs))
      ((windowLaw x (canonicalPathLaw L ν.toMeasure)).map (windowObservation (fun n => Preorder.frestrictLe n) obs)) ≤
      errorBudget x e d := by
  rw [← observedWindow_eq_window_map _ _ _ (fun n => Preorder.measurable_frestrictLe n) _ hm,
    ← observedWindow_eq_window_map _ _ _ (fun n => Preorder.measurable_frestrictLe n) _ hm]
  let P := fun n => (canonicalPathLaw K μ.toMeasure).map (Preorder.frestrictLe n)
  let Q := fun n => (canonicalPathLaw L ν.toMeasure).map (Preorder.frestrictLe n)
  let : ∀ n, IsProbabilityMeasure (P n) := fun n => (Measure.isProbabilityMeasure_map_iff (Preorder.measurable_frestrictLe n).aemeasurable).mpr inferInstance
  let : ∀ n, IsProbabilityMeasure (Q n) := fun n => (Measure.isProbabilityMeasure_map_iff (Preorder.measurable_frestrictLe n).aemeasurable).mpr inferInstance
  unfold eventTotalVariation
  apply csSup_le (eventTVCandidates_nonempty _ _)
  rintro r ⟨E,hE,rfl⟩
  apply conditional_clock_transport hx (observed_event_series hx P obs hm hE) (observed_event_series hx Q obs hm hE)
  intro n
  have hG := hm n hE
  simp only [measureReal_def]
  rw [Measure.prod_apply hG, Measure.prod_apply hG]
  exact (abs_lintegral_toReal_sub_le_eventTotalVariation _ _ (measurable_measure_prodMk_left hG)
    (fun _ => prob_le_one)).trans (mixed_tick_tv K L μ ν he hd hstart hrows n)

end PermanssonResearch.ContinuousTime
