import PermanssonResearch.ContinuousTime.FiniteWindow
import PermanssonResearch.ContinuousTime.CommonClockTV
import PermanssonResearch.Probability.DependentHistoryCommonMass

namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open PermanssonLean.ProbabilitySupport
open PermanssonResearch.Probability
open DependentHistory

/-- An observation of count n, the first n clock marks, and the complete
    corresponding history. For a finite-window path, H n is the prefix type;
    for a marked observation it is the full marked prefix. -/
noncomputable def observedWindow {H : ℕ → Type*} [∀ n, MeasurableSpace (H n)]
    {Z : Type*} [MeasurableSpace Z] (x : ℝ) (P : ∀ n, Measure (H n))
    (obs : ∀ n, H n × (ℕ → ℝ) → Z) : Measure Z :=
  Measure.sum fun n => ENNReal.ofReal (weight x n) • ((P n).prod uniformSequence).map (obs n)

theorem observed_event_series {H : ℕ → Type*} [∀ n, MeasurableSpace (H n)]
    {Z : Type*} [MeasurableSpace Z] {x : ℝ} (hx : 0 ≤ x) (P : ∀ n, Measure (H n))
    [∀ n, IsProbabilityMeasure (P n)] (obs : ∀ n, H n × (ℕ → ℝ) → Z)
    (hm : ∀ n, Measurable (obs n)) {E : Set Z} (hE : MeasurableSet E) :
    HasSum (fun n => weight x n * ((P n).prod uniformSequence).real (obs n ⁻¹' E))
      ((observedWindow x P obs).real E) := by
  let f (n : ℕ) := ENNReal.ofReal (weight x n) * (P n).prod uniformSequence (obs n ⁻¹' E)
  have he : observedWindow x P obs E = ∑' n, f n := by
    simp [observedWindow, Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul, Measure.map_apply (hm _) hE, f]
  have major (n : ℕ) : f n ≤ ENNReal.ofReal (weight x n) := by
    exact mul_le_of_le_one_right bot_le prob_le_one
  have hnorm := (poissonWeights_sum x).tsum_eq
  have hbound : (∑' n, f n) ≤ 1 := by
    calc
      _ ≤ ∑' n, ENNReal.ofReal (weight x n) := ENNReal.tsum_le_tsum major
      _ = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg (weight_nonneg hx) (poissonWeights_sum x).summable, hnorm]; simp
  have hs := (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hbound)).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (major n)), ← he] at hs
  simpa only [f, ENNReal.toReal_mul, ENNReal.toReal_ofReal (weight_nonneg hx _), measureReal_def] using hs

theorem observed_common_clock {H : ℕ → Type*} [∀ n, MeasurableSpace (H n)]
    {Z : Type*} [MeasurableSpace Z] {x e d : ℝ} (hx : 0 ≤ x)
    (μ ν ξ : Measure (H 0)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (K L R : ∀ n, Kernel (H n) (H (n+1)))
    [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (L n)] [∀ n, IsFiniteKernel (R n)]
    (hξμ : ξ ≤ μ) (hξν : ξ ≤ ν) (hRK : ∀ n, R n ≤ K n) (hRL : ∀ n, R n ≤ L n)
    (he : e ≤ 1) (hd : d ≤ 1) (hinit : ENNReal.ofReal (1-e) ≤ ξ univ)
    (hrow : ∀ n h, ENNReal.ofReal (1-d) ≤ R n h univ)
    (obs : ∀ n, H n × (ℕ → ℝ) → Z) (hm : ∀ n, Measurable (obs n))
    {E : Set Z} (hE : MeasurableSet E) :
    |(observedWindow x (evolution μ K) obs).real E - (observedWindow x (evolution ν L) obs).real E| ≤
      errorBudget x e d := by
  let : ∀ n, IsProbabilityMeasure (evolution μ K n) := evolution_probability μ K
  let : ∀ n, IsProbabilityMeasure (evolution ν L n) := evolution_probability ν L
  apply conditional_clock_transport hx (observed_event_series hx _ obs hm hE) (observed_event_series hx _ obs hm hE)
  intro n
  let G := obs n ⁻¹' E
  have hG : MeasurableSet G := hm n hE
  have ht := prefix_tv_le_product μ ν ξ K L R hξμ hξν hRK hRL (fun _ => d) (fun _ => hd) hrow he hinit n
  simp only [measureReal_def]
  rw [Measure.prod_apply hG, Measure.prod_apply hG]
  apply le_trans (abs_lintegral_toReal_sub_le_eventTotalVariation _ _
    (measurable_measure_prodMk_left hG) (fun _ => prob_le_one))
  simpa [DependentHistory.retained] using ht

end PermanssonResearch.ContinuousTime
