import PermanssonResearch.ContinuousTime.Occupation
import PermanssonResearch.ContinuousTime.ActualClockPath
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual elapsed time in an eventual closed class. No irreducibility is required.
A realized path selects its own class; its limiting class occupancy is random when
the initial law has more than one possible eventual class. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace ArrivalClock

theorem count_ge_after (c : ArrivalClock) (n : ℕ) {t : ℝ} (ht : c.arrival n ≤ t) :
    n ≤ c.count t := by
  have hh := c.count_mono ht
  rw [c.count_arrival] at hh
  omega

/-- After entry, the elapsed score includes all completed visits and the last holding interval.
The exact intercept is the entire pre-entry deviation from the eventual score. -/
theorem elapsed_after_entry {Y : Type*} (c : ArrivalClock) (z : ℕ → Y) (f : Y → ℝ)
    (N : ℕ) (L : ℝ) (hc : ∀ k ≥ N, f (z k) = L) {t : ℝ} (ht : c.arrival N ≤ t) :
    c.elapsedScore z f t = t*L + (∑ k ∈ Finset.range N, c.duration k * f (z k)) - c.start N * L := by
  have tail (m : ℕ) : (∑ k ∈ Finset.range (N+m), c.duration k * f (z k)) =
      (∑ k ∈ Finset.range N, c.duration k * f (z k)) + (c.start (N+m) - c.start N) * L := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, Finset.sum_range_succ, ih, hc (N+m) (Nat.le_add_right _ _)]
      unfold duration
      ring
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (c.count_ge_after N ht)
  rw [elapsedScore, eval, hm, tail, hc (N+m) (Nat.le_add_right _ _)]
  ring

theorem elapsed_converges_after_entry {Y : Type*} (c : ArrivalClock) (z : ℕ → Y) (f : Y → ℝ)
    (L : ℝ) (entry : ∃ N, ∀ k ≥ N, f (z k) = L) :
    Tendsto (fun t => c.elapsedScore z f t / t) atTop (𝓝 L) := by
  obtain ⟨N, hN⟩ := entry
  let D := (∑ k ∈ Finset.range N, c.duration k * f (z k)) - c.start N * L
  have hlim : Tendsto (fun t : ℝ => L + D * t⁻¹) atTop (𝓝 (L + D*0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  rw [mul_zero, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (c.arrival N), eventually_gt_atTop (0 : ℝ)] with t ht ht0
  rw [c.elapsed_after_entry z f N L hN ht]
  dsimp [D]
  field_simp [ht0.ne']
  ring

theorem start_before (c : ArrivalClock) {t : ℝ} (ht : 0 ≤ t) : c.start (c.count t) ≤ t := by
  cases h : c.count t with
  | zero => exact ht
  | succ n => exact arrived (show n < c.count t by omega)

theorem elapsed_unit_bounds {Y : Type*} (c : ArrivalClock) (z : ℕ → Y) (f : Y → ℝ)
    (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ c.elapsedScore z f t ∧ c.elapsedScore z f t ≤ t := by
  have last : 0 ≤ t - c.start (c.count t) := sub_nonneg.mpr (c.start_before ht)
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (c.duration_nonneg k) (hf0 _))
      (mul_nonneg last (hf0 _))
  · calc
      _ ≤ c.elapsedScore z (fun _ => 1) t :=
        add_le_add (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hf1 _) (c.duration_nonneg k))
          (mul_le_mul_of_nonneg_left (hf1 _) last)
      _ = t := c.elapsedScore_one z t

theorem measurable_start (n : ℕ) : Measurable (fun c : ArrivalClock => c.start n) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact (measurable_pi_apply n).comp measurable_arrival

theorem measurable_elapsed {Y : Type*} [MeasurableSpace Y] {f : Y → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable (fun p : ArrivalClock × (ℕ → Y) => p.1.elapsedScore p.2 f t) := by
  let G := fun (q : (ArrivalClock × (ℕ → Y)) × ℕ) =>
    (∑ k ∈ Finset.range q.2, q.1.1.duration k * f (q.1.2 k)) +
      (t-q.1.1.start q.2) * f (q.1.2 q.2)
  have hG : Measurable G := by
    apply measurable_from_prod_countable_left
    intro n
    apply Measurable.add
    · exact (Finset.range n).measurable_fun_sum fun k _ =>
        ((((measurable_start (k+1)).sub (measurable_start k)).comp measurable_fst).mul
          (hf.comp ((measurable_pi_apply k).comp measurable_snd)))
    · exact (measurable_const.sub ((measurable_start n).comp measurable_fst)).mul
        (hf.comp ((measurable_pi_apply n).comp measurable_snd))
  exact hG.comp (measurable_id.prodMk (measurable_count.comp (measurable_fst.prodMk measurable_const)))

end ArrivalClock

/-- Transfer a skeleton's basin/class selection on its actual probability law to the
independent real-time clock. Positive or unequal holding times before entry can change
finite-time occupation while the limiting class indicator agrees pathwise. -/
theorem actual_class_occupation {Y : Type*} [MeasurableSpace Y] (r : PositiveRate)
    (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ] (f : Y → ℝ) (L : (ℕ → Y) → ℝ)
    (selection : ∀ᵐ z ∂μ, ∃ N, ∀ k ≥ N, f (z k) = L z) :
    ∀ᵐ p ∂(uniformSequence.prod μ),
      Tendsto (fun t => (clockOf r p.1).elapsedScore p.2 f t / t) atTop (𝓝 (L p.2)) := by
  have hp := (Measure.quasiMeasurePreserving_snd (μ := uniformSequence) (ν := μ)).ae selection
  filter_upwards [hp] with p h
  exact (clockOf r p.1).elapsed_converges_after_entry p.2 f _ h

/-- Dominated convergence for any bounded calendar score with a realized pathwise limit. -/
theorem expected_elapsed_of_ae {Y : Type*} [MeasurableSpace Y] (r : PositiveRate)
    (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ] (f : Y → ℝ) (hf : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) (L : (ℕ → Y) → ℝ)
    (limit : ∀ᵐ p ∂uniformSequence.prod μ,
      Tendsto (fun t => (clockOf r p.1).elapsedScore p.2 f t / t) atTop (𝓝 (L p.2))) :
    Tendsto (fun t => ∫ p, (clockOf r p.1).elapsedScore p.2 f t / t ∂uniformSequence.prod μ)
      atTop (𝓝 (∫ z, L z ∂μ)) := by
  let F := fun (t : ℝ) (p : (ℕ → ℝ) × (ℕ → Y)) => (clockOf r p.1).elapsedScore p.2 f t / t
  have hF (t : ℝ) : Measurable (F t) := ((ArrivalClock.measurable_elapsed hf t).comp
    (((measurable_clockOf r).comp measurable_fst).prodMk measurable_snd)).div_const t
  have hb : ∀ᶠ t : ℝ in atTop, ∀ᵐ p ∂uniformSequence.prod μ, ‖F t p‖ ≤ (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    apply Filter.Eventually.of_forall
    intro p
    have hh := (clockOf r p.1).elapsed_unit_bounds p.2 f hf0 hf1 ht.le
    change ‖(clockOf r p.1).elapsedScore p.2 f t / t‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hh.1 ht.le), div_le_iff₀ ht, one_mul]
    exact hh.2
  have H := tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Filter.Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hb (integrable_const 1)
    limit
  simpa only [integral_fun_snd, probReal_univ, one_smul] using H

/-- The expected calendar fraction converges to the mixture of the realized class
scores with their actual selection probabilities, over all positive real times. -/
theorem expected_class_occupation {Y : Type*} [MeasurableSpace Y] (r : PositiveRate)
    (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ] (f : Y → ℝ) (hf : Measurable f)
    (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1) (L : (ℕ → Y) → ℝ)
    (selection : ∀ᵐ z ∂μ, ∃ N, ∀ k ≥ N, f (z k) = L z) :
    Tendsto (fun t => ∫ p, (clockOf r p.1).elapsedScore p.2 f t / t ∂uniformSequence.prod μ)
      atTop (𝓝 (∫ z, L z ∂μ)) :=
  expected_elapsed_of_ae r μ f hf hf0 hf1 L (actual_class_occupation r μ f L selection)

end PermanssonResearch.ContinuousTime
