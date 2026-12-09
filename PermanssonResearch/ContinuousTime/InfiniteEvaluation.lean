import PermanssonResearch.ContinuousTime.CountLaw
import PermanssonResearch.ContinuousTime.FiniteWindow
import PermanssonResearch.ContinuousTime.WindowExit

namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set PermanssonLean

theorem actual_count_law (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) :
    uniformSequence.map (fun u => (clockOf r u).count t) = countLaw (r.val*t) := by
  apply Measure.ext_of_singleton
  intro n
  have hm : Measurable (fun u => (clockOf r u).count t) := ArrivalClock.measurable_count.comp ((measurable_clockOf r).prodMk (measurable_const (a := t)))
  rw [Measure.map_apply hm (measurableSet_singleton _), countLaw_atom]
  exact poisson_count_atom r n ht

/-- On the infinite waiting-time construction, the count and entire state
    skeleton are independent. Events that depend on the count and prefix
    therefore have exactly the finite-window mixture at the same horizon. -/
theorem counted_skeleton_law {Y : Type*} [MeasurableSpace Y]
    (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ] (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) :
    (uniformSequence.prod μ).map (fun p => ((clockOf r p.1).count t, p.2)) =
      (countLaw (r.val*t)).prod μ := by
  have hm : Measurable (fun u => (clockOf r u).count t) := ArrivalClock.measurable_count.comp ((measurable_clockOf r).prodMk (measurable_const (a := t)))
  rw [← actual_count_law r ht]
  simpa [Function.comp_def, Prod.map_def] using (Measure.map_prod_map uniformSequence μ hm measurable_id).symm

theorem counted_event {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ]
    (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) {E : Set (ℕ × (ℕ → Y))} (hE : MeasurableSet E) :
    (uniformSequence.prod μ) ((fun p => ((clockOf r p.1).count t, p.2)) ⁻¹' E) =
      ∑' n, ENNReal.ofReal (weight (r.val*t) n) * μ (Prod.mk n ⁻¹' E) := by
  have hm : Measurable (fun u => (clockOf r u).count t) := ArrivalClock.measurable_count.comp ((measurable_clockOf r).prodMk (measurable_const (a := t)))
  have hmap : Measurable (fun p : (ℕ → ℝ) × (ℕ → Y) => ((clockOf r p.1).count t, p.2)) :=
    (hm.comp measurable_fst).prodMk measurable_snd
  rw [← Measure.map_apply hmap hE, counted_skeleton_law μ r ht]
  simp only [countLaw, Measure.prod_sum_left, Measure.sum_apply _ hE, Measure.prod_smul_left,
    Measure.smul_apply, smul_eq_mul, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hE]

theorem actual_eval_law {Y : Type*} [MeasurableSpace Y] (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ]
    (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) {D : Set Y} (hD : MeasurableSet D) :
    (uniformSequence.prod μ).map (visibleAt r t) D =
      ∑' n, ENNReal.ofReal (weight (r.val*t) n) * μ ((fun z => z n) ⁻¹' D) := by
  have hm : Measurable fun p : ℕ × (ℕ → Y) => p.2 p.1 :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply k
  rw [Measure.map_apply (measurable_visibleAt r t) hD]
  exact counted_event μ r ht (hm hD)

open ApplicationBridge.EquilibriumTransportReceipt

theorem actual_typed_endpoint {ns nx na : ℕ} (w : ApplicationBridge.FiniteWorldInput ns nx na)
    (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) (y z : State ns nx) :
    (clockSkeletonLaw (model w) (Measure.dirac y)).map (visibleAt r t) {z} =
      ENNReal.ofReal (transition (typedMatrix w) (r.val*t) y z) := by
  let K := (model w).inducedKernel
  let : IsMarkovKernel K := StrategicWorldModel.inducedKernel_isMarkov _
  have law : (model w).pathLaw (Measure.dirac y) =
      MultipleLimit.FiniteCanonicalPath.canonicalPathLaw K (Measure.dirac y) := rfl
  have H := entry_series (typedMatrix w) (r.val*t) y z
  have hx := mul_nonneg r.pos.le ht
  have hK := typed_stochastic w
  rw [clockSkeletonLaw, actual_eval_law _ r ht (measurableSet_singleton z), law, ← H.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (weight_nonneg hx n) ((hK.pow n).nonneg y z)) H.summable]
  apply tsum_congr; intro n
  rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton z),
    MultipleLimit.CanonicalKernelMarginals.canonical_eval_eq_kernel_pow,
    kernel_powers_atoms _ _ hK (Composition.FinitePrimitiveSurvival.primitive_atom w),
    ENNReal.ofReal_mul (weight_nonneg hx n)]

theorem actual_typed_survival {ns nx na : ℕ} (w : ApplicationBridge.FiniteWorldInput ns nx na)
    (Q : Finset (State ns nx)) (y : State ns nx) (r : PositiveRate) {t : ℝ} (ht : 0 < t) :
    clockSkeletonLaw (model w) (Measure.dirac y)
      {p | ∀ s ∈ Icc 0 t, visibleAt r s p ∈ (↑Q : Set _)} =
      ENNReal.ofReal (retained (typedMatrix w) (↑Q : Set _) (r.val*t) y) := by
  let B : Set (State ns nx) := Q
  have hm : MeasurableSet {q : ℕ × (ℕ → State ns nx) | q.2 ∈ tickRetention B q.1} := by
    change MeasurableSet {q : ℕ × (ℕ → State ns nx) | ∀ k ≤ q.1, q.2 k ∈ B}
    rw [Set.ofPred_forall]; apply MeasurableSet.iInter; intro k
    convert (measurableSet_le (measurable_const (a := k)) (measurable_fst (α := ℕ)
      (β := (ℕ → State ns nx)))).compl.union (((measurable_pi_apply k).comp measurable_snd)
        (MeasurableSet.of_discrete (s := B))) using 1
    ext; simp [imp_iff_not_or]
  rw [through_time_event r ht.le, ← typed_window_survival w Q y r ht,
    window_retention_measure _ _ ht MeasurableSet.of_discrete]
  exact counted_event _ r ht.le hm

end PermanssonResearch.ContinuousTime
