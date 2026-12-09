import PermanssonResearch.ContinuousTime.CalendarOccupation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.Nat.Nth

namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

theorem measurable_wait (r : PositiveRate) : Measurable (waitTime r) := Real.measurable_log.neg.div_const _

theorem integrable_wait (r : PositiveRate) : Integrable (waitTime r) uniform01 := by
  have h : IntegrableOn Real.log (Ioc (0:ℝ) 1) := (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).1
  have hi : IntegrableOn Real.log (Ioo (0:ℝ) 1) := h.mono_set Ioo_subset_Ioc_self
  exact hi.neg.div_const _

theorem mean_wait (r : PositiveRate) : (∫ u, waitTime r u ∂uniform01) = 1/r.val := by
  simp only [waitTime, integral_div, integral_neg, uniform01]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_log]
  simp

/-- The clock law holds on every deterministic infinite subsequence, however sparse. -/
theorem waits_subsequence (r : PositiveRate) (a : ℕ → ℕ) (hinj : Function.Injective a) :
    ∀ᵐ u ∂uniformSequence, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, waitTime r (u (a k))) / n)
      atTop (𝓝 (1/r.val)) := by
  let E := fun k (u : ℕ → ℝ) => u (a k)
  let W := fun k (u : ℕ → ℝ) => waitTime r (E k u)
  have mp (k : ℕ) : MeasurePreserving (E k) uniformSequence uniform01 :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => uniform01) (a k)
  have hw (k : ℕ) : Measurable (W k) := (measurable_wait r).comp (mp k).measurable
  have hlaw (k : ℕ) : HasLaw (W k) (uniform01.map (waitTime r)) uniformSequence :=
    ⟨(hw k).aemeasurable, by rw [← (mp k).map_eq, Measure.map_map (measurable_wait r) (mp k).measurable]; rfl⟩
  have hindep := iIndepFun_infinitePi (P := fun _ : ℕ => uniform01) (fun _ => measurable_wait r)
  have h := strong_law_ae_real (μ := uniformSequence) W ((mp 0).integrable_comp_of_integrable (integrable_wait r))
    (fun i j hij => hindep.indepFun (hinj.ne hij)) (fun k => (hlaw k).identDistrib (hlaw 0))
  have he : (∫ u, W 0 u ∂uniformSequence) = 1/r.val := by
    rw [← mean_wait r]
    rw [← (mp 0).map_eq, integral_map (mp 0).measurable.aemeasurable (measurable_wait r).aestronglyMeasurable]
  rw [he] at h
  exact h

/-- Enumerating visits cannot bias the independent uniform clock. -/
theorem waits_selected (r : PositiveRate) (p : ℕ → Prop) [DecidablePred p] {L : ℝ}
    (hc : Tendsto (fun n : ℕ => (Nat.count p n : ℝ)/n) atTop (𝓝 L)) :
    ∀ᵐ u ∂uniformSequence, Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, if p k then waitTime r (u k) else 0) / n)
      atTop (𝓝 ((1/r.val)*L)) := by
  have rearrange (v : ℕ → ℝ) (n : ℕ) : (∑ k ∈ Finset.range n, if p k then v k else 0) =
      ∑ i ∈ Finset.range (Nat.count p n), v (Nat.nth p i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.count_succ]
      by_cases hp : p n
      · simp [hp, Finset.sum_range_succ, Nat.nth_count hp]
      · simp [hp]
  by_cases hinf : (Set.ofPred p).Infinite
  · have hcount : Tendsto (Nat.count p) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (Nat.nth p b)] with n hn
      exact (Nat.count_nth_of_infinite hinf b) ▸ Nat.count_monotone p hn
    filter_upwards [waits_subsequence r (Nat.nth p) (Nat.nth_strictMono hinf).injective] with u hu
    apply ((hu.comp hcount).mul hc).congr'
    filter_upwards [hcount.eventually (eventually_gt_atTop 0)] with n hn
    rw [rearrange]
    change ((∑ i ∈ Finset.range (Nat.count p n), waitTime r (u (Nat.nth p i)))) / _ * _ = _
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  · have hf := Set.not_infinite.mp hinf
    obtain ⟨b,hb⟩ := hf.bddAbove
    have after (n : ℕ) (hn : b < n) : ¬ p n := fun hp => (hb (show n ∈ Set.ofPred p from hp)).not_gt hn
    have stable (n : ℕ) (hn : b+1 ≤ n) : Nat.count p n = Nat.count p (b+1) := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => simpa [Nat.count_succ, after n (by omega)] using ih
    have zeroLimit (v : ℕ → ℝ) : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, if p k then v k else 0)/n)
        atTop (𝓝 0) := by
      apply (tendsto_const_div_atTop_nhds_zero_nat _).congr'
      filter_upwards [eventually_ge_atTop (b+1)] with n hn
      rw [rearrange, stable n hn]
    have he : L = 0 := tendsto_nhds_unique hc (by
      apply (tendsto_const_div_atTop_nhds_zero_nat _).congr'
      filter_upwards [eventually_ge_atTop (b+1)] with n hn
      rw [stable n hn])
    simp only [he, mul_zero]
    exact ae_of_all _ fun u => zeroLimit (fun k => waitTime r (u k))

end PermanssonResearch.ContinuousTime
