import PermanssonResearch.ContinuousTime.CalendarOccupation

namespace PermanssonResearch.ContinuousTime.ArrivalClock
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

theorem count_tendsto (c : ArrivalClock) : Tendsto c.count atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (c.arrival n)] with t ht
  exact c.count_ge_after n ht

private theorem shift_average {F : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => F (n+1) / n) atTop (𝓝 a) := by
  have hr : Tendsto (fun n : ℕ => 1+(1:ℝ)/n) atTop (𝓝 (1+0)) := tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [add_zero] at hr
  have hp := (h.comp (tendsto_add_atTop_nat 1)).mul hr
  rw [mul_one] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change F (n+1) / (n+1:ℕ) * (1+(1:ℝ)/n) = _
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- The incomplete final holding interval is squeezed between completed averages at
successive renewals. Convergence is for all real times, and the score may vary inside a class. -/
theorem elapsed_of_completed {Y : Type*} (c : ArrivalClock) (z : ℕ → Y) (f : Y → ℝ)
    (hf : ∀ y, 0 ≤ f y) {a L : ℝ} (ha : 0 < a)
    (clock : Tendsto (fun n : ℕ => c.start n / n) atTop (𝓝 a))
    (score : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, c.duration k * f (z k)) / n)
      atTop (𝓝 (a*L))) : Tendsto (fun t => c.elapsedScore z f t / t) atTop (𝓝 L) := by
  let S := fun n => ∑ k ∈ Finset.range n, c.duration k * f (z k)
  have ratio {F G : ℕ → ℝ} (hF : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 (a*L)))
      (hG : Tendsto (fun n : ℕ => G n / n) atTop (𝓝 a)) : Tendsto (fun n => F n/G n) atTop (𝓝 L) := by
    have hl := hF.div hG ha.ne'
    rw [mul_div_cancel_left₀ _ ha.ne'] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change F n / n / (G n / n) = _
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have lo := (ratio (F := S) score (shift_average clock)).comp c.count_tendsto
  have hi := (ratio (F := fun n => S (n+1)) (shift_average score) clock).comp c.count_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hpos : 0 ≤ S (c.count t) := Finset.sum_nonneg fun k _ => mul_nonneg (c.duration_nonneg k) (hf _)
    have bound : S (c.count t) ≤ c.elapsedScore z f t := le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (c.start_before ht.le)) (hf _))
    exact (div_le_div_of_nonneg_left hpos ht (c.before_next t).le).trans (div_le_div_of_nonneg_right bound ht.le)
  · filter_upwards [eventually_gt_atTop (c.arrival 0)] with t ht
    have ht0 := c.first_pos.trans ht
    have hpos : 0 < c.start (c.count t) := by
      cases e : c.count t with
      | zero => have := c.count_mono ht.le; simp [e] at this
      | succ k => exact c.first_pos.trans_le (c.increasing.monotone (Nat.zero_le k))
    have hS : 0 ≤ S (c.count t+1) := Finset.sum_nonneg fun k _ => mul_nonneg (c.duration_nonneg k) (hf _)
    have bound : c.elapsedScore z f t ≤ S (c.count t+1) := by
      simp only [elapsedScore, eval, S, Finset.sum_range_succ, add_le_add_iff_left]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (c.before_next t).le _) (hf _)
    exact (div_le_div_of_nonneg_right bound ht0.le).trans (div_le_div_of_nonneg_left hS hpos (c.start_before ht0.le))

end PermanssonResearch.ContinuousTime.ArrivalClock
