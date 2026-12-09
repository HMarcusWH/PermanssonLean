import PermanssonResearch.ContinuousTime.ErgodicOccupation
import PermanssonResearch.ContinuousTime.CalendarRegime
import PermanssonResearch.MultipleLimit.StationaryCanonicalShift

namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Filter Set PermanssonLean RegimeSpecification
open scoped Topology
attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov
open MultipleLimit.FiniteCanonicalPath MultipleLimit.ClassStationarySelectionLaw
open MultipleLimit.FiniteKernelInvariantUniqueness MultipleLimit.KernelCommunication MultipleLimit.CanonicalClassSelector

theorem elapsed_atom_sum {Y : Type*} [Fintype Y] [DecidableEq Y] (c : ArrivalClock) (z : ℕ → Y)
    (f : Y → ℝ) (t : ℝ) :
    c.elapsedScore z f t = ∑ j : Y, c.elapsedScore z (fun y => if y=j then 1 else 0) t * f j := by
  classical
  simp only [ArrivalClock.elapsedScore, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    simp [mul_ite, ite_mul]
  · simp [mul_ite, ite_mul]

variable {S X A H : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]
variable [MeasurableSpace H] [Fintype H] [DecidableEq H]
variable [TopologicalSpace S] [TopologicalSpace X]
variable [Fintype (JointState S X)] [DecidableEq (JointState S X)] [Nonempty (JointState S X)]
variable [MeasurableSingletonClass (JointState S X)] [StandardBorelSpace (JointState S X)]

omit [Fintype H] [DecidableEq H] [DecidableEq (JointState S X)] [Nonempty (JointState S X)] [StandardBorelSpace (JointState S X)] in
/-- The frozen region of an exact typed regime is retained at *every* real time
under every admissible basin law on the actual continuous trajectory. -/
theorem exact_calendar_retains (r : PositiveRate) (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) (μ : ProbabilityMeasure (JointState S X))
    (hinv : IsExactlyInvariant M spec) (hμ : IsAdmissibleInitialLaw spec μ) :
    ∀ᵐ p ∂clockSkeletonLaw M μ.toMeasure, ∀ t : ℝ, 0 ≤ t → visibleAt r t p ∈ spec.region := by
  have closed : ClosedSubset M.inducedKernel spec.region := by
    intro i hi j hij
    by_contra hnot
    have hb : M.inducedKernel i {j} ≤ M.inducedKernel i spec.regionᶜ := measure_mono (Set.singleton_subset_iff.mpr hnot)
    rw [measure_compl spec.region_measurable (measure_ne_top _ _), measure_univ, hinv i hi, tsub_self] at hb
    exact hij.not_ge hb
  let P := canonicalPathLaw M.inducedKernel μ.toMeasure
  have hstart : ∀ᵐ z ∂P, z 0 ∈ spec.region := by
    rw [ae_iff]
    change P ((fun z => z 0) ⁻¹' spec.regionᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) spec.region_measurable.compl,
      MultipleLimit.StationaryCanonical.canonical_eval_zero, measure_compl spec.region_measurable (measure_ne_top _ _),
      measure_univ, admissible_mass_region spec μ hμ, tsub_self]
  have allStates : ∀ᵐ z ∂P, ∀ k, z k ∈ spec.region := by
    filter_upwards [hstart, MultipleLimit.CanonicalClassContinuation.closed_stay_after_entry_ae M.inducedKernel μ spec.region closed] with z hstart hstay
    exact fun k => hstay 0 hstart k (Nat.zero_le k)
  exact (Measure.quasiMeasurePreserving_snd (μ := uniformSequence) (ν := P)).ae allStates |>.mono
    (fun p h t _ => h ((clockOf r p.1).count t))

omit [Fintype H] in
set_option maxHeartbeats 1000000 in
/-- The selected stationary distributions supply an explicit finite check on the frozen
calendar target for every admissible basin law, also for nonconstant descriptors. -/
theorem exact_calendar_of_class_targets (r : PositiveRate) (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) (m : Measure (JointState S X))
    (base : IsExactGeneratedRegime M spec m)
    (targets : ∀ μ : ProbabilityMeasure (JointState S X), IsAdmissibleInitialLaw spec μ →
      ∀ᵐ z ∂M.pathLaw μ.toMeasure, ∀ h : H, (∑ j : JointState S X,
        realPointMass (stationaryForSet M.inducedKernel (CommunicatingClass M.inducedKernel
          (selectedRepresentative M.inducedKernel z))) j * (if spec.descriptor j=h then 1 else 0)) = spec.target.toMeasure.real {h}) :
    IsExactCalendarRegime r M spec m := by
  refine ⟨base, fun μ hμ => ?_⟩
  have hs := canonical_calendar_occupation r M.inducedKernel μ
  have ht := (Measure.quasiMeasurePreserving_snd (μ := uniformSequence) (ν := M.pathLaw μ.toMeasure)).ae (targets μ hμ)
  filter_upwards [hs, ht] with p hp htarget
  intro h
  let f := fun j : JointState S X => if spec.descriptor j=h then (1:ℝ) else 0
  have hsum := tendsto_finsetSum Finset.univ fun j _ => (hp j).mul_const (f j)
  rw [← htarget h]
  apply hsum.congr
  intro t
  rw [elapsed_atom_sum (clockOf r p.1) p.2 f, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

end PermanssonResearch.ContinuousTime
