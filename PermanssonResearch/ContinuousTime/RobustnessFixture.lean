import PermanssonResearch.ContinuousTime.FiniteWindowTV
import PermanssonResearch.ContinuousTime.InfiniteEvaluation
import Mathlib.Probability.Distributions.Bernoulli

namespace PermanssonResearch.ContinuousTime.RobustnessFixture
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- An initial Bernoulli miss and a fresh independent leak at each calendar tick. -/
noncomputable def tickRow (a b : unitInterval) (k : ℕ) : Measure Bool :=
  bernoulliMeasure true false (if k = 0 then a else b)
instance (a b : unitInterval) (k : ℕ) : IsProbabilityMeasure (tickRow a b k) := by
  unfold tickRow
  infer_instance
noncomputable def leakLaw (a b : unitInterval) := Measure.infinitePi (tickRow a b)
instance (a b : unitInterval) : IsProbabilityMeasure (leakLaw a b) := by
  unfold leakLaw
  infer_instance

theorem tick_survival (a b : unitInterval) (n : ℕ) :
    leakLaw a b (tickRetention {true} n) = ENNReal.ofReal ((a : ℝ) * (b : ℝ)^n) := by
  classical
  have cyl : tickRetention {true} n = Set.pi (↑(Finset.range (n+1)) : Set ℕ) (fun _ => {true}) := by
    ext z
    simp [tickRetention, Set.mem_pi]
  rw [cyl, leakLaw, Measure.infinitePi_pi (tickRow a b) (fun _ _ => measurableSet_singleton _)]
  have atom (k : ℕ) : tickRow a b k {true} = ENNReal.ofReal (if k = 0 then (a : ℝ) else b) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    congr 1
    change (tickRow a b k).real {true} = _
    unfold tickRow
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp) (by simp)]
    split <;> rfl
  simp_rw [atom]
  rw [ENNReal.ofReal_mul a.2.1, ENNReal.ofReal_pow b.2.1]
  clear cyl
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, pow_succ]; simp [mul_assoc]

/-- Exact, nonasymptotic witnessed loss on a measurable visible retention event. -/
theorem sharp_calendar_leak (a b : unitInterval) {x T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) :
    1 - (windowLaw x (leakLaw a b)).real {w | ∀ s ∈ Icc 0 T, windowAt T s w ∈ ({true} : Set Bool)} =
      errorBudget x (1-a) (1-b) := by
  have h := poisson_common_mass x (1-a) (1-b)
  simp only [sub_sub_cancel] at h
  have hs : windowLaw x (leakLaw a b) {w | ∀ s ∈ Icc 0 T, windowAt T s w ∈ ({true} : Set Bool)} =
      ENNReal.ofReal ((a : ℝ)*Real.exp (-(x*(1-b)))) := by
    rw [window_retention_measure _ _ hT (measurableSet_singleton _), ← h.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (weight_nonneg hx n) (mul_nonneg a.2.1 (pow_nonneg b.2.1 n))) h.summable]
    apply tsum_congr
    intro n
    rw [tick_survival, ENNReal.ofReal_mul (weight_nonneg hx n)]
  rw [measureReal_def, hs, ENNReal.toReal_ofReal (mul_nonneg a.2.1 (Real.exp_pos _).le)]
  simp [errorBudget]

/-- The same witness attains the envelope for retention of the actual exponential-time
trajectory. For the no-leak baseline its retention probability is exactly one. -/
theorem sharp_actual_leak (r : PositiveRate) (a b : unitInterval) {T : ℝ} (hT : 0 < T) :
    1 - (uniformSequence.prod (leakLaw a b)).real {p | ∀ s ∈ Icc 0 T, visibleAt r s p ∈ ({true} : Set Bool)} =
      errorBudget (r.val*T) (1-a) (1-b) := by
  let E := {q : ℕ × (ℕ → Bool) | q.2 ∈ tickRetention {true} q.1}
  have hE : MeasurableSet E := by
    have he : E = ⋃ n : ℕ, {n} ×ˢ tickRetention {true} n := by ext q; simp [E]
    rw [he]
    exact .iUnion fun n => (measurableSet_singleton n).prod (measurable_tickRetention (measurableSet_singleton _) n)
  have eq := counted_event (leakLaw a b) r hT.le hE
  have hw := window_retention_measure (r.val*T) (leakLaw a b) hT (measurableSet_singleton true)
  have ha := sharp_calendar_leak a b (mul_nonneg r.pos.le hT.le) hT
  rw [measureReal_def, hw] at ha
  rw [measureReal_def, through_time_event r hT.le]
  rw [← ha]
  exact congrArg (fun m : ℝ≥0∞ => 1 - m.toReal) eq

/-- A deterministic action mark is observed only when a tick occurs. The two
physical paths both stay at the sole visible state for their entire lifetimes. -/
def actionObserved (mark : Bool) (w : WindowSample Unit) : Bool := if w.1 = 0 then false else mark

theorem same_visible_opposite_marks {x : ℝ} (hx : 0 < x) (P : Measure (ℕ → Unit)) [IsProbabilityMeasure P] :
    windowLaw x P (actionObserved false ⁻¹' {true}) ≠ windowLaw x P (actionObserved true ⁻¹' {true}) := by
  have nfalse : actionObserved false ⁻¹' {true} = ∅ := by ext w; simp [actionObserved]
  have ntrue : actionObserved true ⁻¹' {true} = Prod.fst ⁻¹' ({0}ᶜ : Set ℕ) := by
    ext w
    simp [actionObserved]
  rw [nfalse, ntrue, measure_empty]
  let : IsProbabilityMeasure (countLaw x) := countLaw_probability hx.le
  have eq : windowLaw x P (Prod.fst ⁻¹' ({0}ᶜ : Set ℕ)) = countLaw x ({0}ᶜ) := by
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton _).compl]
    simp [windowLaw, Measure.map_fst_prod]
  rw [eq, measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ, countLaw_atom]
  have hlt : ENNReal.ofReal (weight x 0) < 1 := by
    simpa [weight] using (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))
  exact (tsub_pos_of_lt hlt).ne

end PermanssonResearch.ContinuousTime.RobustnessFixture
