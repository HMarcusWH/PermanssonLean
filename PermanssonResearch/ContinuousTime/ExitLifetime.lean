import PermanssonResearch.ContinuousTime.InfiniteEvaluation
import PermanssonResearch.ContinuousTime.Persistence
import PermanssonLean.Regime.Persistence

namespace PermanssonResearch.ContinuousTime
open scoped ENNReal
open MeasureTheory ProbabilityTheory Set PermanssonLean PermanssonLean.RegimeSpecification

variable {Y : Type*} [MeasurableSpace Y]

/-- Calendar time spent before the first exit. The integrand stays zero after
    the first departure, even if the state later returns. -/
noncomputable def exitLifetime (r : PositiveRate) (B : Set Y) (p : (ℕ → ℝ) × (ℕ → Y)) : ℝ≥0∞ :=
  volume {t : ℝ | 0 ≤ t ∧ ∀ k ≤ (clockOf r p.1).count t, p.2 k ∈ B}

omit [MeasurableSpace Y] in
theorem exitLifetime_forever (r : PositiveRate) (B : Set Y) (p : (ℕ → ℝ) × (ℕ → Y))
    (h : ∀ s : ℝ, 0 ≤ s → visibleAt r s p ∈ B) : exitLifetime r B p = ⊤ := by
  have hk := ((always_iff_skeleton (clockOf r p.1) p.2 B).mp h)
  simp only [exitLifetime, hk, implies_true, and_true]
  exact Real.volume_Ici

omit [MeasurableSpace Y] in
theorem exitLifetime_outside (r : PositiveRate) (B : Set Y) (p : (ℕ → ℝ) × (ℕ → Y))
    (h : p.2 0 ∉ B) : exitLifetime r B p = 0 := by
  have ha (t : ℝ) : ¬ ∀ k ≤ (clockOf r p.1).count t, p.2 k ∈ B := fun ha => h (ha 0 (Nat.zero_le _))
  simp [exitLifetime, ha]

omit [MeasurableSpace Y] in
/-- If the (n+1)-st tick is the first departure, the random lifetime is
    exactly its arrival time, including self-loops and all earlier holds. -/
theorem exitLifetime_first (r : PositiveRate) (B : Set Y) (p : (ℕ → ℝ) × (ℕ → Y))
    (n : ℕ) (hin : ∀ k ≤ n, p.2 k ∈ B) (hout : p.2 (n+1) ∉ B) :
    exitLifetime r B p = ENNReal.ofReal ((clockOf r p.1).arrival n) := by
  let c := clockOf r p.1
  have h : {t : ℝ | 0 ≤ t ∧ ∀ k ≤ c.count t, p.2 k ∈ B} = Ico 0 (c.arrival n) := by
    ext t
    change (0 ≤ t ∧ _) ↔ 0 ≤ t ∧ t < c.arrival n
    apply and_congr_right
    intro _
    constructor
    · intro hall
      have hh : c.count t ≤ n := by
        by_contra hb
        exact hout (hall (n+1) (by omega))
      exact (c.before_next t).trans_le (c.increasing.monotone hh)
    · intro ht k hk
      apply hin
      by_contra hb
      exact ht.not_ge (c.arrived (by omega : n < c.count t))
  change volume {t : ℝ | 0 ≤ t ∧ ∀ k ≤ c.count t, p.2 k ∈ B} = _
  rw [h, Real.volume_Ico, sub_zero]

private theorem measurable_alive (r : PositiveRate) {B : Set Y} (hB : MeasurableSet B) :
    MeasurableSet {q : ((ℕ → ℝ) × (ℕ → Y)) × ℝ |
      0 ≤ q.2 ∧ ∀ k ≤ (clockOf r q.1.1).count q.2, q.1.2 k ∈ B} := by
  apply MeasurableSet.inter (measurableSet_le measurable_const measurable_snd)
  change MeasurableSet {q : ((ℕ → ℝ) × (ℕ → Y)) × ℝ | ∀ k ≤ (clockOf r q.1.1).count q.2, q.1.2 k ∈ B}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  have hc : Measurable (fun q : ((ℕ → ℝ) × (ℕ → Y)) × ℝ => (clockOf r q.1.1).count q.2) :=
    ArrivalClock.measurable_count.comp (((measurable_clockOf r).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  convert (measurableSet_le (measurable_const (a := k)) hc).compl.union
    (((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)) hB) using 1
  ext; simp [imp_iff_not_or]

theorem expected_exit_lifetime (μ : Measure ((ℕ → ℝ) × (ℕ → Y))) [IsProbabilityMeasure μ]
    (r : PositiveRate) {B : Set Y} (hB : MeasurableSet B) :
    ∫⁻ p, exitLifetime r B p ∂μ = ∫⁻ t in Ici (0 : ℝ), μ {p | ∀ s ∈ Icc 0 t, visibleAt r s p ∈ B} := by
  let E := {q : ((ℕ → ℝ) × (ℕ → Y)) × ℝ | 0 ≤ q.2 ∧ ∀ k ≤ (clockOf r q.1.1).count q.2, q.1.2 k ∈ B}
  have hm : MeasurableSet E := measurable_alive r hB
  change (∫⁻ p, volume ((Prod.mk p) ⁻¹' E) ∂μ) = _
  rw [← Measure.prod_apply hm, Measure.prod_apply_symm hm, ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  by_cases ht : 0 ≤ t
  · rw [Set.indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht), through_time_event r ht]
    simp [E, ht, Set.preimage]
  · rw [Set.indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht)]
    simp [E, ht, Set.preimage]

open ApplicationBridge.EquilibriumTransportReceipt

theorem actual_typed_survival_nonnegative {ns nx na : ℕ} (w : ApplicationBridge.FiniteWorldInput ns nx na)
    (Q : Finset (State ns nx)) (y : State ns nx) (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) :
    clockSkeletonLaw (model w) (Measure.dirac y)
      {p | ∀ s ∈ Icc 0 t, visibleAt r s p ∈ (↑Q : Set _)} =
      ENNReal.ofReal (retained (typedMatrix w) (↑Q : Set _) (r.val*t) y) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    rw [through_time_event r le_rfl, mul_zero, retained_zero]
    simp only [ArrivalClock.count_zero, Nat.le_zero, forall_eq]
    change (uniformSequence.prod ((model w).pathLaw (Measure.dirac y)))
      (Prod.snd ⁻¹' ((fun z : ℕ → State ns nx => z 0) ⁻¹' (↑Q : Set _))) = _
    rw [← Measure.map_apply measurable_snd ((measurable_pi_apply 0) MeasurableSet.of_discrete), Measure.map_snd_prod]
    simp only [measure_univ, one_smul]
    rw [← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, StrategicWorldModel.pathLaw_eval_zero,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases h : y ∈ Q <;> simp [h, regionIndicator, Set.indicator]
  · exact actual_typed_survival w Q y r h

/-- The expected first-exit duration, including infinite values, is the
    integral of the unnormalised typed killed semigroup's row survival. -/
theorem expected_typed_killed_lifetime {ns nx na : ℕ} (w : ApplicationBridge.FiniteWorldInput ns nx na)
    (Q : Finset (State ns nx)) (y : State ns nx) (r : PositiveRate) :
    ∫⁻ p, exitLifetime r (↑Q : Set _) p ∂clockSkeletonLaw (model w) (Measure.dirac y) =
      ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (retained (typedMatrix w) (↑Q : Set _) (r.val*t) y) := by
  let : IsProbabilityMeasure (clockSkeletonLaw (model w) (Measure.dirac y)) := by unfold clockSkeletonLaw; infer_instance
  rw [expected_exit_lifetime _ r MeasurableSet.of_discrete]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
  exact actual_typed_survival_nonnegative w Q y r ht

variable {S X A H : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace H]

/-- Every regional start has calendar-time persistence exactly when every
    regional row closes. A guarantee for a particular basin only concerns
    starts in that basin. -/
theorem all_starts_invariance (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) (r : PositiveRate) :
    IsExactlyInvariant M spec ↔ ∀ y ∈ spec.region,
      clockSkeletonLaw M (Measure.dirac y) {p | ∀ t : ℝ, 0 ≤ t → visibleAt r t p ∈ spec.region} = 1 := by
  simp_rw [never_exit_law M _ r spec.region_measurable]
  exact exactInvariant_iff_survivalForever M spec

/-- A closed reachable support C inside B suffices for every basin start
    in C. Rows of B outside C are unrestricted. -/
theorem basin_closed_support (M : StrategicWorldModel S X A)
    (spec support : RegimeSpecification (JointState S X) H) (r : PositiveRate)
    (basin : Set (JointState S X)) (hb : basin ⊆ support.region)
    (hsub : support.region ⊆ spec.region) (hc : IsExactlyInvariant M support) :
    ∀ y ∈ basin, clockSkeletonLaw M (Measure.dirac y)
      {p | ∀ t : ℝ, 0 ≤ t → visibleAt r t p ∈ spec.region} = 1 := by
  intro y hy
  let : IsProbabilityMeasure (clockSkeletonLaw M (Measure.dirac y)) := by unfold clockSkeletonLaw; infer_instance
  apply le_antisymm prob_le_one
  rw [← (all_starts_invariance M support r).mp hc y (hb hy)]
  exact measure_mono fun p hp t ht => hsub (hp t ht)

theorem absorbing_expected_lifetime (M : StrategicWorldModel S X A)
    (spec : RegimeSpecification (JointState S X) H) (r : PositiveRate)
    (hc : IsExactlyInvariant M spec) {y : JointState S X} (hy : y ∈ spec.region) :
    ∫⁻ p, exitLifetime r spec.region p ∂clockSkeletonLaw M (Measure.dirac y) = ⊤ := by
  let μ := clockSkeletonLaw M (Measure.dirac y)
  let : IsProbabilityMeasure μ := by unfold μ clockSkeletonLaw; infer_instance
  let E := {p : (ℕ → ℝ) × (ℕ → JointState S X) | ∀ k, p.2 k ∈ spec.region}
  have hm : MeasurableSet E := by
    unfold E; rw [Set.ofPred_forall]; exact .iInter fun k =>
      ((measurable_pi_apply k).comp measurable_snd) spec.region_measurable
  have he : E = {p | ∀ t : ℝ, 0 ≤ t → visibleAt r t p ∈ spec.region} := by
    ext p; exact ((always_iff_skeleton (clockOf r p.1) p.2 spec.region)).symm
  have hE : ∀ᵐ p ∂μ, p ∈ E := (ae_mem_iff_measure_eq hm.nullMeasurableSet).mpr (by
    rw [he, measure_univ]; exact (all_starts_invariance M spec r).mp hc y hy)
  change ∫⁻ p, exitLifetime r spec.region p ∂μ = ⊤
  calc
    _ = ∫⁻ _p, (⊤ : ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hE] with p hp
      rw [he] at hp
      exact exitLifetime_forever r spec.region p hp
    _ = ⊤ := by simp

end PermanssonResearch.ContinuousTime
