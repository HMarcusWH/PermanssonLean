import PermanssonResearch.ContinuousTime.WindowRetention
import PermanssonResearch.ContinuousTime.KilledSemigroup
import PermanssonResearch.Composition.FinitePrimitiveSurvival

namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Y : Type*} [MeasurableSpace Y]

def tickRetention (B : Set Y) (n : ℕ) := {z : ℕ → Y | ∀ k ≤ n, z k ∈ B}

theorem measurable_tickRetention {B : Set Y} (hB : MeasurableSet B) (n : ℕ) :
    MeasurableSet (tickRetention B n) := by
  unfold tickRetention
  rw [Set.ofPred_forall]
  exact .iInter fun k => by
    by_cases h : k ≤ n
    · simp only [h, true_implies]
      exact (show Measurable (fun z : ℕ → Y => z k) from measurable_pi_apply k) hB
    · simp [h]

theorem window_retention_measure (x : ℝ) (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T) {B : Set Y} (hB : MeasurableSet B) :
    windowLaw x μ {w | ∀ s ∈ Icc 0 T, windowAt T s w ∈ B} =
      ∑' n, ENNReal.ofReal (weight x n) * μ (tickRetention B n) := by
  let E := {w : WindowSample Y | w.2.2 ∈ tickRetention B w.1}
  have hE : MeasurableSet E := by
    change MeasurableSet {w : WindowSample Y | ∀ k ≤ w.1, w.2.2 k ∈ B}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    convert (measurableSet_le (measurable_const (a := k)) (measurable_fst (α := ℕ)
      (β := (ℕ → ℝ) × (ℕ → Y)))).compl.union (((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)) hB) using 1
    ext; simp [imp_iff_not_or]
  have hc : ∀ᵐ w ∂windowLaw x μ, ∀ k : ℕ, w.2.1 k ∈ Ioo 0 1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae positive_uniform_coordinates)
  have hd : ∀ᵐ w ∂windowLaw x μ, Function.Injective w.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae ae_distinct_uniforms)
  calc
    _ = windowLaw x μ E := by
      apply measure_congr
      filter_upwards [hc, hd] with w hw hi
      exact propext (window_retention_iff w.1 hw hi w.2.2 hT B)
    _ = _ := by
      rw [window_event x μ hE]
      apply tsum_congr; intro n
      congr 1
      change (uniformSequence.prod μ) (Prod.snd ⁻¹' tickRetention B n) = _
      rw [← Measure.map_apply measurable_snd (measurable_tickRetention hB n), Measure.map_snd_prod]
      simp

open Composition.FinitePrimitiveSurvival
open ApplicationBridge.EquilibriumTransportReceipt

theorem primitive_killed_powers {ns nx na : ℕ} (w : ApplicationBridge.FiniteWorldInput ns nx na)
    (Q : Finset (State ns nx)) (n : ℕ) (y : State ns nx) :
    ((killed (typedMatrix w) (↑Q : Set _)) ^ n).mulVec (regionIndicator (↑Q : Set _)) y =
      (survive w Q n y : ℝ) := by
  induction n generalizing y with
  | zero => simp [survive, regionIndicator, apply_ite]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct] at ih ⊢
    simp_rw [ih]
    by_cases hy : y ∈ Q
    · simp [killed, typedMatrix, survive, hy, ite_mul]
    · simp [killed, survive, hy]

theorem typed_window_survival {ns nx na : ℕ} (w : ApplicationBridge.FiniteWorldInput ns nx na)
    (Q : Finset (State ns nx)) (y : State ns nx) (r : PositiveRate) {T : ℝ} (hT : 0 < T) :
    windowLaw (r.val*T) ((model w).pathLaw (Measure.dirac y))
        {p | ∀ s ∈ Icc 0 T, windowAt T s p ∈ (↑Q : Set _)} =
      ENNReal.ofReal (retained (typedMatrix w) (↑Q : Set _) (r.val*T) y) := by
  rw [window_retention_measure _ _ hT MeasurableSet.of_discrete]
  have hs := retained_series (typedMatrix w) (↑Q : Set _) (r.val*T) y
  have hn (n : ℕ) : (∑ j, ((killed (typedMatrix w) (↑Q : Set _)) ^ n) y j *
      regionIndicator (↑Q : Set _) j) = (survive w Q n y : ℝ) := primitive_killed_powers w Q n y
  simp only [hn] at hs
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg
    (weight_nonneg (mul_nonneg r.pos.le hT.le) n) (by exact_mod_cast survive_nonneg w Q n y)) hs.summable]
  apply tsum_congr; intro n
  rw [ENNReal.ofReal_mul (weight_nonneg (mul_nonneg r.pos.le hT.le) _)]
  congr 1
  exact actual_value w Q n y

end PermanssonResearch.ContinuousTime
