import PermanssonResearch.ContinuousTime.PoissonRenewal
import Mathlib.Probability.Independence.InfinitePi

namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Exactly n completed waits, computed entirely from the first n+1 uniforms. -/
def countEvent (r : PositiveRate) : (n : ℕ) → ℝ → (Fin (n+1) → ℝ) → Prop
  | 0, t, u => t < waitTime r (u 0)
  | n+1, t, u => waitTime r (u 0) ≤ t ∧ countEvent r n (t - waitTime r (u 0)) (fun i => u i.succ)

theorem measurable_countEvent (r : PositiveRate) (n : ℕ) :
    MeasurableSet {p : ℝ × (Fin (n+1) → ℝ) | countEvent r n p.1 p.2} := by
  induction n with
  | zero =>
    exact measurableSet_lt measurable_fst (by unfold waitTime; fun_prop)
  | succ n ih =>
    apply MeasurableSet.inter (measurableSet_le (by unfold waitTime; fun_prop) measurable_fst)
    apply ih.preimage (f := fun p : ℝ × (Fin ((n+1)+1) → ℝ) =>
      (p.1-waitTime r (p.2 0), fun i : Fin (n+1) => p.2 i.succ))
    apply Measurable.prodMk
    · unfold waitTime; fun_prop
    · exact Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd

theorem finite_count_distribution (r : PositiveRate) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin (n+1) => uniform01) {u | countEvent r n t u} =
      ENNReal.ofReal (weight (r.val*t) n) := by
  induction n generalizing t with
  | zero =>
    change Measure.pi _ ((fun u : Fin 1 → ℝ => u 0) ⁻¹' {v | t < waitTime r v}) = _
    have hm : MeasurableSet {v | t < waitTime r v} :=
      measurableSet_lt measurable_const (Real.measurable_log.neg.div_const _)
    rw [← Measure.map_apply (measurable_pi_apply 0) hm, (measurePreserving_eval _ 0).map_eq, wait_tail r ht]
    simp [weight]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((n+1)+1) => ℝ) 0
    let D : Set (ℝ × (Fin (n+1) → ℝ)) := {p | waitTime r p.1 ≤ t ∧ countEvent r n (t - waitTime r p.1) p.2}
    have hm : MeasurableSet D := by
      unfold D
      apply MeasurableSet.inter (measurableSet_le (show Measurable (fun p : ℝ × (Fin (n+1) → ℝ) => waitTime r p.1) from (Real.measurable_log.comp measurable_fst).neg.div_const _) measurable_const)
      apply (measurable_countEvent r n).preimage (f := fun p : ℝ × (Fin (n+1) → ℝ) => (t - waitTime r p.1, p.2))
      exact (measurable_const.sub ((Real.measurable_log.comp measurable_fst).neg.div_const _)).prodMk measurable_snd
    have H := (measurePreserving_piFinSuccAbove (fun _ : Fin ((n+1)+1) => uniform01) 0).map_eq
    have he : {u | countEvent r (n+1) t u} = e ⁻¹' D := by
      ext u
      simp [countEvent, e, D, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail_def]
    rw [he, ← Measure.map_apply e.measurable hm]
    change (Measure.map _ _)=_ at H
    rw [H, Measure.prod_apply hm]
    apply Eq.trans _ (uniform_wait_renewal r ht n)
    apply lintegral_congr
    intro u
    by_cases hw : waitTime r u ≤ t
    · simp [D, hw, ih (sub_nonneg.mpr hw)]
    · simp [D, hw]


private noncomputable def prefixSum (r : PositiveRate) (u : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, waitTime r (u i)

private theorem prefixSum_split (r : PositiveRate) (u : ℕ → ℝ) (n : ℕ) :
    prefixSum r u (n+1) = waitTime r (u 0) + prefixSum r (fun i => u (i+1)) n := by
  simpa [prefixSum, add_comm] using Finset.sum_range_succ' (fun i => waitTime r (u i)) n

private theorem countEvent_sum (r : PositiveRate) (n : ℕ) (u : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ waitTime r (u i)) {t : ℝ} (ht : 0 ≤ t) :
    countEvent r n t (fun i => u i) ↔ prefixSum r u n ≤ t ∧ t < prefixSum r u (n+1) := by
  induction n generalizing u t with
  | zero => simp [countEvent, prefixSum, ht]
  | succ n ih =>
    rw [countEvent, prefixSum_split r u (n+1), prefixSum_split r u n]
    have hn : 0 ≤ prefixSum r (fun i => u (i+1)) n := Finset.sum_nonneg fun i _ => hu _
    constructor
    · rintro ⟨hw, h⟩
      have hh := (ih (fun i => u (i+1)) (fun i => hu _) (sub_nonneg.mpr hw)).mp h
      simp only [Fin.val_zero] at hh
      constructor <;> linarith
    · rintro ⟨hs, he⟩
      have hw : waitTime r (u 0) ≤ t := by linarith
      refine ⟨hw, (ih (fun i => u (i+1)) (fun i => hu _) (sub_nonneg.mpr hw)).mpr ?_⟩
      constructor <;> linarith

/-- The first m uniform coordinates have their exact finite product law. -/
theorem project_uniform_prefix (m : ℕ) :
    uniformSequence.map (fun u : ℕ → ℝ => fun i : Fin m => u i) =
      Measure.pi (fun _ : Fin m => uniform01) := by
  rw [uniformSequence, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]
  symm
  apply Measure.pi_eq
  intro s hs
  simpa using Measure.infinitePi_pi (fun _ : Fin m => uniform01)
    (s := Finset.univ) (t := s) (fun i _ => hs i)

theorem clock_countEvent_ae (r : PositiveRate) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ u ∂uniformSequence, (clockOf r u).count t = n ↔ countEvent r n t (fun i => u i) := by
  filter_upwards [clockOf_arrivals r, positive_uniform_coordinates] with u ha hu
  rw [countEvent_sum r n u (fun i => (wait_positive r (hu i)).le) ht]
  let c := clockOf r u
  have hA (k : ℕ) : c.arrival k = prefixSum r u (k+1) := congrFun ha k
  have hl (k : ℕ) : k < c.count t ↔ c.arrival k ≤ t := by
    constructor
    · exact c.arrived
    · intro hh
      by_contra hk
      have hle := c.increasing.monotone (le_of_not_gt hk)
      exact (c.before_next t).not_ge (hle.trans hh)
  cases n with
  | zero =>
    change c.count t = 0 ↔ prefixSum r u 0 ≤ t ∧ t < prefixSum r u 1
    rw [← hA 0]
    simp only [prefixSum, Finset.range_zero, Finset.sum_empty, ht, true_and]
    have := not_congr (hl 0)
    simpa [Nat.not_lt, Nat.le_zero, not_le] using this
  | succ k =>
    change c.count t = k+1 ↔ prefixSum r u (k+1) ≤ t ∧ t < prefixSum r u (k+1+1)
    rw [← hA k, ← hA (k+1), ← hl k, ← not_le (a := c.arrival (k+1)) (b := t), ← hl (k+1)]
    omega

theorem poisson_count_atom (r : PositiveRate) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    uniformSequence {u | (clockOf r u).count t = n} = ENNReal.ofReal (weight (r.val*t) n) := by
  let proj (u : ℕ → ℝ) : Fin (n+1) → ℝ := fun i => u i
  have hp : uniformSequence.map proj = Measure.pi (fun _ : Fin (n+1) => uniform01) := project_uniform_prefix _
  have he : MeasurableSet {v | countEvent r n t v} :=
    (measurable_const.prodMk measurable_id) (measurable_countEvent r n)
  calc
    _ = uniformSequence (proj ⁻¹' {v | countEvent r n t v}) := by
      apply measure_congr
      filter_upwards [clock_countEvent_ae r n ht] with u hu using propext hu
    _ = _ := by
      rw [← Measure.map_apply (by fun_prop) he, hp, finite_count_distribution r n ht]

end PermanssonResearch.ContinuousTime
