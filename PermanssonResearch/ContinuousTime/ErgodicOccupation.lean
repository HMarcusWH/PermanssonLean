import PermanssonResearch.ContinuousTime.CompletedOccupation
import PermanssonResearch.ContinuousTime.ClockSubsequence
import PermanssonResearch.MultipleLimit.FiniteOccupationStrongLaw

namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open MultipleLimit
open FiniteCanonicalPath KernelCommunication CanonicalClassSelector ClassStationarySelectionLaw
open FiniteOccupationStrongLaw FiniteOccupationVector FiniteOccupationTelescoping
open FiniteKernelInvariantUniqueness

variable {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] [DecidableEq Y]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
private theorem count_indicator (z : ℕ → Y) (j : Y) (n : ℕ) :
    (Nat.count (fun k => z k = j) n : ℝ) = ∑ k ∈ Finset.range n, indicatorAt z j k := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.count_succ, Finset.sum_range_succ]; by_cases h : z n = j <;> simp [h, indicatorAt, ih]

/-- Independent exponential holding times preserve the limiting frequencies of every
finite state, even for dependent skeletons and random limits. -/
theorem calendar_frequency (r : PositiveRate) (P : Measure (ℕ → Y)) [IsProbabilityMeasure P]
    (j : Y) (L : (ℕ → Y) → ℝ) (hL : Measurable L)
    (freq : ∀ᵐ z ∂P, Tendsto (fun n : ℕ => (Nat.count (fun k => z k = j) n : ℝ)/n) atTop (𝓝 (L z))) :
    ∀ᵐ p ∂uniformSequence.prod P,
      Tendsto (fun t => (clockOf r p.1).elapsedScore p.2 (fun y => if y=j then 1 else 0) t / t) atTop (𝓝 (L p.2)) := by
  let a := 1/r.val
  let F := fun (n : ℕ) (u : ℕ → ℝ) (z : ℕ → Y) => (∑ k ∈ Finset.range n,
    if z k = j then waitTime r (u k) else 0)/(n:ℝ)
  have hF (n : ℕ) : Measurable (fun p : (ℕ → ℝ) × (ℕ → Y) => F n p.1 p.2) := by
    apply Measurable.div_const
    exact (Finset.range n).measurable_fun_sum fun k _ => Measurable.ite
      (show MeasurableSet {a : (ℕ → ℝ) × (ℕ → Y) | a.2 k = j} from
        (show Measurable (fun a : (ℕ → ℝ) × (ℕ → Y) => a.2 k) from (measurable_pi_apply k).comp measurable_snd) (measurableSet_singleton j))
      ((measurable_wait r).comp ((measurable_pi_apply k).comp measurable_fst)) measurable_const
  have hE := measurableSet_tendsto_fun (l := atTop) hF ((measurable_const (a := a)).mul (hL.comp measurable_snd))
  have hsel : ∀ᵐ p ∂uniformSequence.prod P, Tendsto (fun n => F n p.1 p.2) atTop (𝓝 (a*L p.2)) := by
    apply (Measure.ae_prod_iff_ae_ae hE).mpr
    apply (Measure.ae_ae_comm hE).mpr
    filter_upwards [freq] with z hz
    exact waits_selected r _ hz
  have hclock := (Measure.quasiMeasurePreserving_fst (μ := uniformSequence) (ν := P)).ae (clockOf_arrivals r)
  have htime := (Measure.quasiMeasurePreserving_fst (μ := uniformSequence) (ν := P)).ae (waits_subsequence r id Function.injective_id)
  filter_upwards [hsel, hclock, htime] with p hscore harr htime
  let c := clockOf r p.1
  have start (n : ℕ) : c.start n = ∑ k ∈ Finset.range n, waitTime r (p.1 k) := by
    cases n with
    | zero => simp [ArrivalClock.start]
    | succ n => exact congrFun harr n
  have duration (k : ℕ) : c.duration k = waitTime r (p.1 k) := by simp [ArrivalClock.duration, start, Finset.sum_range_succ]
  apply c.elapsed_of_completed p.2 _ (by intro y; split <;> norm_num) (one_div_pos.mpr r.pos)
  · simpa only [start, id_eq] using htime
  · simpa only [duration, mul_ite, mul_one, mul_zero] using hscore

variable [Fintype Y] [Nonempty Y] [StandardBorelSpace Y]

/-- For every finite homogeneous chain the random limiting calendar occupation equals
the true invariant measure of the selected recurrent class, including periodic chains. -/
theorem canonical_calendar_occupation (r : PositiveRate) (K : Kernel Y Y) [IsMarkovKernel K]
    (μ : ProbabilityMeasure Y) : ∀ᵐ p ∂uniformSequence.prod (canonicalPathLaw K μ.toMeasure),
      ∀ j : Y, Tendsto (fun t => (clockOf r p.1).elapsedScore p.2 (fun y => if y=j then 1 else 0) t / t)
        atTop (𝓝 (realPointMass (stationaryForSet K (CommunicatingClass K (selectedRepresentative K p.2))) j)) := by
  apply ae_all_iff.mpr
  intro j
  apply calendar_frequency r (canonicalPathLaw K μ.toMeasure) j (fun z => realPointMass (stationaryForSet K (CommunicatingClass K (selectedRepresentative K z))) j)
  · exact (measurable_of_finite (fun i => realPointMass (stationaryForSet K (CommunicatingClass K i)) j)).comp
      (selectedRepresentative_measurable K)
  filter_upwards [canonical_empirical_vector_ae_limit K μ] with z hz
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [count_indicator, empiricalVector, div_eq_mul_inv, mul_comm] using (tendsto_pi_nhds.mp hz j)

/-- The expected physical-time occupation is the barycenter of the actual random
class invariant laws. No randomness is removed from the preceding pathwise theorem. -/
theorem expected_canonical_calendar (r : PositiveRate) (K : Kernel Y Y) [IsMarkovKernel K]
    (μ : ProbabilityMeasure Y) (j : Y) :
    Tendsto (fun t => ∫ p, (clockOf r p.1).elapsedScore p.2 (fun y => if y=j then 1 else 0) t / t
      ∂uniformSequence.prod (canonicalPathLaw K μ.toMeasure)) atTop
      (𝓝 (∑ i : Y, (canonicalPathLaw K μ.toMeasure).real ((selectedRepresentative K) ⁻¹' {i}) *
        realPointMass (stationaryForSet K (CommunicatingClass K i)) j)) := by
  let g := fun i => realPointMass (stationaryForSet K (CommunicatingClass K i)) j
  have hw := (canonical_calendar_occupation r K μ).mono (fun p h => h j)
  have he := expected_elapsed_of_ae r (canonicalPathLaw K μ.toMeasure) (fun y => if y=j then (1:ℝ) else 0)
    (measurable_of_finite _) (by intro y; split <;> norm_num) (by intro y; split <;> norm_num)
    (fun z => g (selectedRepresentative K z)) hw
  have hsel := selectedRepresentative_measurable K
  have hg : Measurable g := measurable_of_finite _
  have hi : Integrable g ((canonicalPathLaw K μ.toMeasure).map (selectedRepresentative K)) := Integrable.of_finite
  rw [← integral_map hsel.aemeasurable hg.aestronglyMeasurable, integral_fintype hi] at he
  simpa only [g, map_measureReal_apply hsel (measurableSet_singleton _), smul_eq_mul] using he

end PermanssonResearch.ContinuousTime
