import PermanssonResearch.ContinuousTime.ClockNonexplosion
import PermanssonResearch.ContinuousTime.ClockEvaluation

/-! A total measurable realization of the actual independent clock and skeleton.
    A deterministic unit clock on the null exceptional set makes the random
    variable total without altering any almost-sure claim. -/

namespace PermanssonResearch.ContinuousTime

open MeasureTheory ProbabilityTheory Set PermanssonLean

private def regular (r : PositiveRate) (u : ℕ → ℝ) : Prop :=
  (0 < arrivalAt r u 0) ∧ (∀ n, arrivalAt r u n < arrivalAt r u (n+1)) ∧
  ∀ N : ℕ, ∃ n, (N : ℝ) < arrivalAt r u n

theorem measurable_arrivalAt (r : PositiveRate) (n : ℕ) :
    Measurable (fun u => arrivalAt r u n) := by
  unfold arrivalAt waitTime
  fun_prop

private theorem regular_measurable (r : PositiveRate) : MeasurableSet {u | regular r u} := by
  unfold regular
  apply MeasurableSet.inter (measurableSet_lt measurable_const (measurable_arrivalAt r 0))
  apply MeasurableSet.inter
  · change MeasurableSet {u | ∀ n, arrivalAt r u n < arrivalAt r u (n+1)}
    rw [Set.ofPred_forall]
    exact .iInter fun n => measurableSet_lt (measurable_arrivalAt r n) (measurable_arrivalAt r (n+1))
  · change MeasurableSet {u | ∀ N : ℕ, ∃ n, (N : ℝ) < arrivalAt r u n}
    simp_rw [Set.ofPred_forall, Set.ofPred_exists]
    exact .iInter fun N => .iUnion fun n => measurableSet_lt measurable_const (measurable_arrivalAt r n)

private theorem ae_regular (r : PositiveRate) : ∀ᵐ u ∂uniformSequence, regular r u := by
  filter_upwards [clock_nonexplosion r] with u hu
  obtain ⟨c, hc⟩ := hu
  unfold regular
  rw [← hc]
  exact ⟨c.first_pos, fun n => c.increasing (Nat.lt_succ_self n), fun N => c.unbounded N⟩

private noncomputable def unitClock : ArrivalClock where
  arrival n := (n : ℝ) + 1
  first_pos := by norm_num
  increasing := fun i j h => by
    change (i : ℝ) + 1 < (j : ℝ) + 1
    have hh : (i : ℝ) < (j : ℝ) := by exact_mod_cast h
    linarith
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, by linarith⟩

noncomputable def clockOf (r : PositiveRate) (u : ℕ → ℝ) : ArrivalClock := by
  classical
  exact if h : regular r u then
    ⟨arrivalAt r u, h.1, strictMono_nat_of_lt_succ h.2.1, fun t => by
      obtain ⟨N, hN⟩ := exists_nat_gt t
      obtain ⟨n, hn⟩ := h.2.2 N
      exact ⟨n, hN.trans hn⟩⟩
    else unitClock

theorem clockOf_arrivals (r : PositiveRate) :
    ∀ᵐ u ∂uniformSequence, (clockOf r u).arrival = arrivalAt r u := by
  filter_upwards [ae_regular r] with u hu
  simp [clockOf, hu]

theorem measurable_clockOf (r : PositiveRate) : Measurable (clockOf r) := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro n
  have eq : (fun u => (clockOf r u).arrival n) = fun u =>
      if regular r u then arrivalAt r u n else unitClock.arrival n := by
    funext u
    by_cases hu : regular r u <;> simp [clockOf, hu]
  change Measurable (fun u => (clockOf r u).arrival n)
  rw [eq]
  exact Measurable.ite (regular_measurable r) (measurable_arrivalAt r n) measurable_const

variable {Y : Type*} [MeasurableSpace Y]

noncomputable def visibleAt (r : PositiveRate) (t : ℝ) (p : (ℕ → ℝ) × (ℕ → Y)) :=
  (clockOf r p.1).eval p.2 t

theorem measurable_visibleAt (r : PositiveRate) (t : ℝ) : Measurable (visibleAt (Y := Y) r t) :=
  ArrivalClock.measurable_eval.comp (((measurable_clockOf r).comp measurable_fst).prodMk
    measurable_const |>.prodMk measurable_snd)

omit [MeasurableSpace Y] in
theorem through_time_event (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t) (B : Set Y) :
    {p : (ℕ → ℝ) × (ℕ → Y) | ∀ s ∈ Icc 0 t, visibleAt r s p ∈ B} =
    {p | ∀ n ≤ (clockOf r p.1).count t, p.2 n ∈ B} := by
  ext p
  exact (clockOf r p.1).through_iff_ticks p.2 B ht

theorem measurable_through_time (r : PositiveRate) {t : ℝ} (ht : 0 ≤ t)
    {B : Set Y} (hB : MeasurableSet B) :
    MeasurableSet {p : (ℕ → ℝ) × (ℕ → Y) | ∀ s ∈ Icc 0 t, visibleAt r s p ∈ B} := by
  rw [through_time_event r ht]
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  have hcount : Measurable (fun p : (ℕ → ℝ) × (ℕ → Y) => (clockOf r p.1).count t) :=
    ArrivalClock.measurable_count.comp (((measurable_clockOf r).comp measurable_fst).prodMk measurable_const)
  convert (measurableSet_le (measurable_const (a := n)) hcount).compl.union
    (((measurable_pi_apply n).comp measurable_snd) hB) using 1
  ext p
  simp [imp_iff_not_or]

variable {S X A : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]

noncomputable def timedPathLaw (r : PositiveRate) (M : StrategicWorldModel S X A)
    (μ : Measure (JointState S X)) [IsProbabilityMeasure μ] : Measure (ℝ → JointState S X) :=
  (clockSkeletonLaw M μ).map fun p t => visibleAt r t p

instance (r : PositiveRate) (M : StrategicWorldModel S X A)
    (μ : Measure (JointState S X)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (timedPathLaw r M μ) := by
  let : IsProbabilityMeasure (clockSkeletonLaw M μ) := by unfold clockSkeletonLaw; infer_instance
  unfold timedPathLaw
  infer_instance

end PermanssonResearch.ContinuousTime
