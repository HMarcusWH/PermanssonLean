import PermanssonResearch.ContinuousTime.ExitLifetime
import PermanssonResearch.ContinuousTime.ScoreEnclosure

/-! A rational interval for retention at every real time, starting from a specified state. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory Set PermanssonLean PermanssonLean.RegimeSpecification
open ApplicationBridge ApplicationBridge.EquilibriumTransportReceipt Composition.FinitePrimitiveSurvival

variable {ns nx na : ℕ}

/-- The tick survival values decrease because their events are nested on the original path law. -/
theorem primitive_survival_antitone (w : FiniteWorldInput ns nx na)
    (Q : Finset (State ns nx)) (y : State ns nx) :
    Antitone (fun n => (survive w Q n y : ℝ)) := by
  intro m n h
  change (survive w Q n y : ℝ) ≤ (survive w Q m y : ℝ)
  apply (ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast survive_nonneg w Q m y)).mp
  rw [← actual_value w Q n y, ← actual_value w Q m y]
  exact measure_mono (survivesThroughSet_antitone (specification Q) h)

/-- The finite unnormalized numerator is computed using the original primitive killed recursion. -/
noncomputable def survivalPartial (w : FiniteWorldInput ns nx na) (Q : Finset (State ns nx))
    (y : State ns nx) (x : ℝ) (N : ℕ) :=
  ∑ k ∈ Finset.range (N+1), coefficient x k * (survive w Q k y : ℝ)

/-- The omitted mass is bounded by the survival at truncation times the whole Poisson tail. -/
theorem retained_tail_interval (w : FiniteWorldInput ns nx na)
    (Q : Finset (State ns nx)) (y : State ns nx) {x : ℝ} (hx : 0 ≤ x)
    (N : ℕ) (h : x < N+2) :
    expLower x N * survivalPartial w Q y x N ≤ retained (typedMatrix w) (↑Q : Set _) x y ∧
    retained (typedMatrix w) (↑Q : Set _) x y ≤
      expUpper x N * survivalPartial w Q y x N +
        (survive w Q N y : ℝ) * min 1 (expUpper x N * expTail x N) := by
  have hn (k : ℕ) : (∑ j, ((killed (typedMatrix w) (↑Q : Set _)) ^ k) y j *
      regionIndicator (↑Q : Set _) j) = (survive w Q k y : ℝ) := primitive_killed_powers w Q k y
  have hs := retained_series (typedMatrix w) (↑Q : Set _) x y
  simp only [hn] at hs
  have nn (k : ℕ) : 0 ≤ (survive w Q k y : ℝ) := by exact_mod_cast survive_nonneg w Q k y
  have split := hs.summable.sum_add_tsum_nat_add (N+1)
  have head : ∑ k ∈ Finset.range (N+1), weight x k * (survive w Q k y : ℝ) =
      Real.exp (-x) * survivalPartial w Q y x N := by
    simp [weight, coefficient, survivalPartial, Finset.mul_sum, mul_assoc]
  rw [hs.tsum_eq, head] at split
  have S : 0 ≤ survivalPartial w Q y x N :=
    Finset.sum_nonneg fun k _ => mul_nonneg (coefficient_nonneg hx k) (nn k)
  have tail0 : 0 ≤ ∑' k : ℕ, weight x (k+(N+1)) * (survive w Q (k+(N+1)) y : ℝ) :=
    tsum_nonneg fun k => mul_nonneg (weight_nonneg hx _) (nn _)
  have seq := ((summable_nat_add_iff (N+1)).mpr hs.summable).hasSum
  have wt := ((summable_nat_add_iff (N+1)).mpr (poissonWeights_sum x).summable).hasSum
  have upper := hasSum_le (fun k : ℕ => mul_le_mul_of_nonneg_left
    (primitive_survival_antitone w Q y (show N ≤ k+(N+1) by omega)) (weight_nonneg hx _))
    seq (wt.mul_right (survive w Q N y : ℝ))
  have top := mul_le_mul_of_nonneg_right (poisson_tail_bound hx N h) (nn N)
  have e := inverse_exp_bounds hx N h
  constructor
  · linarith [mul_le_mul_of_nonneg_right e.1 S]
  · rw [mul_comm (survive w Q N y : ℝ)]
    linarith [mul_le_mul_of_nonneg_right e.2 S]

/-- Receiving theorem for the path event over the full real time interval, including time zero. -/
theorem actual_killed_enclosure (w : FiniteWorldInput ns nx na)
    (Q : Finset (State ns nx)) (y : State ns nx) (r : PositiveRate)
    {t lo hi : ℝ} (ht : 0 ≤ t) (N : ℕ) (h : r.val*t < N+2)
    (hlo : lo ≤ expLower (r.val*t) N * survivalPartial w Q y (r.val*t) N)
    (hhi : min 1 (expUpper (r.val*t) N * survivalPartial w Q y (r.val*t) N +
      (survive w Q N y : ℝ) * min 1 (expUpper (r.val*t) N * expTail (r.val*t) N)) ≤ hi) :
    let event := {p | ∀ s ∈ Icc 0 t, visibleAt r s p ∈ (↑Q : Set _)}
    let law := clockSkeletonLaw (model w) (Measure.dirac y)
    lo ≤ law.real event ∧ law.real event ≤ hi := by
  dsimp only
  have hx := mul_nonneg r.pos.le ht
  have hs := retained_series (typedMatrix w) (↑Q : Set _) (r.val*t) y
  have nonneg : 0 ≤ retained (typedMatrix w) (↑Q : Set _) (r.val*t) y := by
    rw [← hs.tsum_eq]
    apply tsum_nonneg
    intro k
    apply mul_nonneg (weight_nonneg hx k)
    change 0 ≤ ((killed (typedMatrix w) (↑Q : Set _)) ^ k).mulVec (regionIndicator (↑Q : Set _)) y
    rw [primitive_killed_powers]
    exact_mod_cast survive_nonneg w Q k y
  have ident := congrArg ENNReal.toReal (actual_typed_survival_nonnegative w Q y r ht)
  rw [ENNReal.toReal_ofReal nonneg] at ident
  let : IsProbabilityMeasure (clockSkeletonLaw (model w) (Measure.dirac y)) := by
    unfold clockSkeletonLaw; infer_instance
  have bounds := retained_tail_interval w Q y hx N h
  constructor
  · exact (hlo.trans bounds.1).trans ident.ge
  · exact (le_min measureReal_le_one (ident.le.trans bounds.2)).trans hhi

end PermanssonResearch.ContinuousTime
