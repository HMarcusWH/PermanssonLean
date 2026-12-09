import PermanssonResearch.ContinuousTime.InfiniteEvaluation
import PermanssonResearch.RegimeExit.ExitConservation

/-! First-exit destination in calendar time. Regional point starts retain
    the discrete provider's original support convention. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set PermanssonLean PermanssonLean.RegimeSpecification RegimeExit

variable {S X A H : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace H]

/-- Integrate the original first-exit routing measures against the clock-count
    distribution. Every lost unit of regional mass keeps its original destination. -/
noncomputable def clockExitMeasure (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) (y : JointState S X) (r : PositiveRate)
    (t : ℝ) : Measure (JointState S X) :=
  Measure.sum fun n => ENNReal.ofReal (weight (r.val*t) n) • exitRoutingFiniteMeasure M spec y n

private theorem measurable_exit_family (spec : RegimeSpecification (JointState S X) H)
    {D : Set (JointState S X)} (hD : MeasurableSet D) :
    MeasurableSet {q : ℕ × (ℕ → JointState S X) | q.2 ∈ firstExitWithinDestination spec q.1 D} := by
  have he : {q : ℕ × (ℕ → JointState S X) | q.2 ∈ firstExitWithinDestination spec q.1 D} =
      ⋃ k : ℕ, {k} ×ˢ firstExitWithinDestination spec k D := by
    ext q
    simp
  rw [he]
  exact .iUnion fun k => (measurableSet_singleton k).prod (firstExitWithinDestination_measurable spec k D hD)

theorem actual_first_exit_destination (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) {y : JointState S X} (hy : y ∈ spec.region)
    (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) {D : Set (JointState S X)} (hD : MeasurableSet D) :
    clockSkeletonLaw M (Measure.dirac y)
      {p | p.2 ∈ firstExitWithinDestination spec ((clockOf r p.1).count t) D} =
      clockExitMeasure M spec y r t D := by
  unfold clockSkeletonLaw
  apply Eq.trans (counted_event _ r ht (measurable_exit_family spec hD))
  rw [clockExitMeasure, Measure.sum_apply _ hD]
  apply tsum_congr; intro n
  rw [Measure.smul_apply, smul_eq_mul]
  congr 1
  exact (exitRouting_eq_prob_exit_in M spec n hy D hD).symm

theorem clockExit_subprobability (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) {y : JointState S X} (hy : y ∈ spec.region)
    (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) : clockExitMeasure M spec y r t univ ≤ 1 := by
  rw [← actual_first_exit_destination M spec hy r ht MeasurableSet.univ]
  unfold clockSkeletonLaw
  exact prob_le_one

theorem exit_plus_survival (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) {y : JointState S X} (hy : y ∈ spec.region)
    (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) :
    clockExitMeasure M spec y r t univ + clockSkeletonLaw M (Measure.dirac y)
      {p | ∀ s ∈ Icc 0 t, visibleAt r s p ∈ spec.region} = 1 := by
  let μ := clockSkeletonLaw M (Measure.dirac y)
  let : IsProbabilityMeasure μ := by unfold μ clockSkeletonLaw; infer_instance
  let E := {p : (ℕ → ℝ) × (ℕ → JointState S X) | p.2 ∈ firstExitWithinDestination spec ((clockOf r p.1).count t) univ}
  let R := {p : (ℕ → ℝ) × (ℕ → JointState S X) | ∀ s ∈ Icc 0 t, visibleAt r s p ∈ spec.region}
  have hR : MeasurableSet R := measurable_through_time r ht spec.region_measurable
  have hpartition : E ∪ R = {p : (ℕ → ℝ) × (ℕ → JointState S X) | p.2 0 ∈ spec.region} := by
    ext p
    have H := firstExitFinite_partition spec ((clockOf r p.1).count t)
    have h := Set.ext_iff.mp H p.2
    simpa only [E,R, Set.mem_union,Set.mem_ofPred_eq, survivesThroughSet, SurvivesThrough, Set.mem_preimage, visibleAt, (clockOf r p.1).through_iff_ticks p.2 spec.region ht] using h
  have hdis : Disjoint E R := by
    apply Set.disjoint_left.mpr
    intro p he hr
    exact (Set.disjoint_left.mp (firstExitFinite_partition_disjoint spec _)) he
      (((clockOf r p.1).through_iff_ticks p.2 spec.region ht).mp hr)
  rw [← actual_first_exit_destination M spec hy r ht MeasurableSet.univ]
  change μ E + μ R = 1
  rw [← measure_union hdis hR, hpartition]
  change (uniformSequence.prod (M.pathLaw (Measure.dirac y))) (Prod.snd ⁻¹' ((fun z : ℕ → JointState S X => z 0) ⁻¹' spec.region)) = 1
  rw [← Measure.map_apply measurable_snd ((measurable_pi_apply 0) spec.region_measurable), Measure.map_snd_prod]
  simp only [measure_univ, one_smul]
  rw [← Measure.map_apply (measurable_pi_apply 0) spec.region_measurable, StrategicWorldModel.pathLaw_eval_zero,
    Measure.dirac_apply' _ spec.region_measurable, Set.indicator_of_mem hy]
  rfl

end PermanssonResearch.ContinuousTime
