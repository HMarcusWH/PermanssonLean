import PermanssonResearch.ContinuousTime.TypedJumpProcess
import PermanssonResearch.ContinuousTime.ClockPathLaw
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

namespace PermanssonResearch.ContinuousTime
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- An infinite independent sequence visits any uniform measurable event with
    positive probability arbitrarily far out. This elementary cylinder argument
    only uses finite products and a geometric limit. -/
theorem infinitely_often_not_mem {D : Set ℝ} (hD : MeasurableSet D)
    (hp : uniform01 D < 1) :
    ∀ᵐ u ∂uniformSequence, ∀ N : ℕ, ∃ n ≥ N, u n ∉ D := by
  apply ae_all_iff.mpr
  intro N
  rw [ae_iff]
  let E := {u : ℕ → ℝ | ¬ ∃ n ≥ N, u n ∉ D}
  change uniformSequence E = 0
  apply le_antisymm _ zero_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)
  apply Eventually.of_forall
  intro k
  let indices := Finset.Ico N (N+k)
  have incl : E ⊆ Set.pi (↑indices : Set ℕ) (fun _ => D) := by
    intro u hu n hn
    by_contra hn'
    exact hu ⟨n, (Finset.mem_Ico.mp hn).1, hn'⟩
  calc
    uniformSequence E ≤ uniformSequence (Set.pi (↑indices : Set ℕ) (fun _ => D)) := measure_mono incl
    _ = ∏ _ ∈ indices, uniform01 D :=
      Measure.infinitePi_pi (fun _ : ℕ => uniform01) (fun _ _ => hD)
    _ = _ := by simp [indices]

theorem positive_uniform_coordinates :
    ∀ᵐ u ∂uniformSequence, ∀ n : ℕ, u n ∈ Ioo 0 1 := by
  apply ae_all_iff.mpr
  intro n
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => uniform01) n).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ioo)

noncomputable def arrivalAt (r : PositiveRate) (u : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range (n+1), waitTime r (u k)

/-- All finite horizons have finitely many virtual ticks, almost surely. -/
theorem clock_nonexplosion (r : PositiveRate) :
    ∀ᵐ u ∂uniformSequence, ∃ c : ArrivalClock, c.arrival = arrivalAt r u := by
  let D := {x : ℝ | 1 < waitTime r x}
  have hm : MeasurableSet D := measurableSet_lt measurable_const (Real.measurable_log.neg.div_const _)
  have hpos : uniform01 D ≠ 0 := by
    rw [show uniform01 D = _ from wait_tail r (t := 1) zero_le_one]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hp : uniform01 Dᶜ < 1 := lt_of_le_of_ne (prob_le_one) (fun h => hpos ((prob_compl_eq_one_iff hm).mp h))
  filter_upwards [positive_uniform_coordinates, infinitely_often_not_mem hm.compl hp] with u hu hv
  have hw (n : ℕ) : 0 < waitTime r (u n) := wait_positive r (hu n)
  refine ⟨⟨arrivalAt r u, ?_, ?_, ?_⟩, rfl⟩
  · simpa [arrivalAt] using hw 0
  · apply strictMono_nat_of_lt_succ
    intro n
    simpa [arrivalAt, Finset.sum_range_succ _ (n+1)] using hw (n+1)
  · intro t
    by_contra hn
    push Not at hn
    have H := summable_of_sum_range_le (f := fun n => waitTime r (u n)) (c := max t 0)
      (fun n => (hw n).le) (fun n => by
        cases n with
        | zero => simp
        | succ k => exact (hn k).trans (le_max_left _ _))
    have ev := H.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ev
    obtain ⟨k, hk, hlarge⟩ := hv N
    exact (not_lt_of_ge (le_of_lt (hN k hk))) (show 1 < waitTime r (u k) from not_not.mp hlarge)

end PermanssonResearch.ContinuousTime
