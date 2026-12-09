import PermanssonResearch.ContinuousTime.WindowTransport
import PermanssonResearch.Probability.SummablePathScores

/-! Measurable observations of the realized window and full-domain constitutive margins. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open PermanssonLean.ProbabilitySupport
open PermanssonResearch.Probability
open DependentHistory

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
variable {H : ℕ → Type*} [∀ n, MeasurableSpace (H n)]

/-- Read the count-indexed prefix and uniform calendar marks from the sampled window. -/
def windowObservation (project : ∀ n, (ℕ → Y) → H n) (obs : ∀ n, H n × (ℕ → ℝ) → Z)
    (w : WindowSample Y) : Z := obs w.1 (project w.1 w.2.2, w.2.1)

theorem measurable_windowObservation {project : ∀ n, (ℕ → Y) → H n}
    {obs : ∀ n, H n × (ℕ → ℝ) → Z} (hp : ∀ n, Measurable (project n))
    (hm : ∀ n, Measurable (obs n)) : Measurable (windowObservation project obs) := by
  apply measurable_from_prod_countable_right
  intro n
  exact (hm n).comp (((hp n).comp measurable_snd).prodMk measurable_fst)

/-- The count-wise comparison measure is the direct observation of the original window
law. Choosing `Preorder.frestrictLe n` keeps every state or mark up to the last arrival. -/
theorem observedWindow_eq_window_map (x : ℝ) (P : Measure (ℕ → Y)) [IsProbabilityMeasure P]
    (project : ∀ n, (ℕ → Y) → H n) (hp : ∀ n, Measurable (project n))
    (obs : ∀ n, H n × (ℕ → ℝ) → Z) (hm : ∀ n, Measurable (obs n)) :
    observedWindow x (fun n => P.map (project n)) obs =
      (windowLaw x P).map (windowObservation project obs) := by
  ext1 E hE
  have hw := measurable_windowObservation hp hm
  rw [Measure.map_apply hw hE, window_event x P (hw hE)]
  simp only [observedWindow, Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul]
  apply tsum_congr
  intro n
  congr 1
  have hpush : ((P.map (project n)).prod uniformSequence) =
      (uniformSequence.prod P).map (fun q => (project n q.2, q.1)) := by
    have hh := Measure.map_prod_map P uniformSequence (hp n) measurable_id
    rw [Measure.map_id] at hh
    rw [hh, ← Measure.prod_swap (μ := uniformSequence) (ν := P),
      Measure.map_map ((hp n).prodMap measurable_id) measurable_swap]
    rfl
  rw [hpush, Measure.map_apply (hm n) hE,
    Measure.map_apply (show Measurable (fun q : (ℕ → ℝ) × (ℕ → Y) => (project n q.2, q.1)) from
      ((hp n).comp measurable_snd).prodMk measurable_fst) ((hm n) hE)]
  rfl

/-- A common initial sublaw and retained common transition rows on the actual histories. -/
structure WindowComparison (H : ℕ → Type*) [∀ n, MeasurableSpace (H n)] where
  original : Measure (H 0)
  comparison : Measure (H 0)
  common : Measure (H 0)
  origProb : IsProbabilityMeasure original
  compProb : IsProbabilityMeasure comparison
  K : ∀ n, Kernel (H n) (H (n+1))
  L : ∀ n, Kernel (H n) (H (n+1))
  R : ∀ n, Kernel (H n) (H (n+1))
  origMarkov : ∀ n, IsMarkovKernel (K n)
  compMarkov : ∀ n, IsMarkovKernel (L n)
  retainedFinite : ∀ n, IsFiniteKernel (R n)
  commonOrig : common ≤ original
  commonComp : common ≤ comparison
  retainedOrig : ∀ n, R n ≤ K n
  retainedComp : ∀ n, R n ≤ L n
  initialError : ℝ
  rowError : ℝ
  initialError_le : initialError ≤ 1
  rowError_le : rowError ≤ 1
  initialMass : ENNReal.ofReal (1-initialError) ≤ common univ
  rowMass : ∀ n h, ENNReal.ofReal (1-rowError) ≤ R n h univ

namespace WindowComparison

variable (m : WindowComparison H)
variable (x : ℝ) (obs : ∀ n, H n × (ℕ → ℝ) → Z)
noncomputable def originalLaw := observedWindow x (evolution m.original m.K) obs
noncomputable def comparisonLaw := observedWindow x (evolution m.comparison m.L) obs

theorem tv {x : ℝ} (hx : 0 ≤ x) (hm : ∀ n, Measurable (obs n)) :
    eventTotalVariation (m.originalLaw x obs) (m.comparisonLaw x obs) ≤
      errorBudget x m.initialError m.rowError := by
  let := m.origProb
  let := m.compProb
  let := m.origMarkov
  let := m.compMarkov
  let := m.retainedFinite
  unfold eventTotalVariation
  apply csSup_le (eventTVCandidates_nonempty _ _)
  rintro r ⟨E,hE,rfl⟩
  exact observed_common_clock hx _ _ _ _ _ _ m.commonOrig m.commonComp m.retainedOrig
    m.retainedComp m.initialError_le m.rowError_le m.initialMass m.rowMass obs hm hE

end WindowComparison

theorem observedWindow_probability {x : ℝ} (hx : 0 ≤ x) (P : ∀ n, Measure (H n))
    [∀ n, IsProbabilityMeasure (P n)] {obs : ∀ n, H n × (ℕ → ℝ) → Z}
    (hm : ∀ n, Measurable (obs n)) : IsProbabilityMeasure (observedWindow x P obs) := by
  constructor
  simp only [observedWindow, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    smul_eq_mul, Measure.map_apply (hm _) MeasurableSet.univ, preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (weight_nonneg hx) (poissonWeights_sum x).summable,
    (poissonWeights_sum x).tsum_eq, ENNReal.ofReal_one]

namespace WindowComparison

theorem score (m : WindowComparison H) {x : ℝ} (hx : 0 ≤ x)
    (obs : ∀ n, H n × (ℕ → ℝ) → Z) (hm : ∀ n, Measurable (obs n))
    (f : Z → ℝ) (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1) :
    |(∫ z, f z ∂m.originalLaw x obs) - (∫ z, f z ∂m.comparisonLaw x obs)| ≤
        errorBudget x m.initialError m.rowError := by
  let := m.origProb
  let := m.compProb
  let := m.origMarkov
  let := m.compMarkov
  let := evolution_probability m.original m.K
  let := evolution_probability m.comparison m.L
  let : IsProbabilityMeasure (m.originalLaw x obs) := observedWindow_probability hx _ hm
  let : IsProbabilityMeasure (m.comparisonLaw x obs) := observedWindow_probability hx _ hm
  exact (bounded_score_integral_error _ _ f hf h0 h1).trans (m.tv obs hx hm)

/-- Separate certified baseline and intervention budgets, at every transported start
in the declared domain. `margin` may be a different gap for every start. -/
theorem full_domain_margin {S : Type*} (D : Set S) (B J : S → WindowComparison H)
    {x : ℝ} (hx : 0 ≤ x) (obs : ∀ n, H n × (ℕ → ℝ) → Z) (hm : ∀ n, Measurable (obs n))
    (f : Z → ℝ) (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1)
    (margin : S → ℝ) (gap : ∀ s ∈ D, margin s ≤
      (∫ z, f z ∂(B s).originalLaw x obs) - (∫ z, f z ∂(J s).originalLaw x obs)) :
    ∀ s ∈ D, margin s - errorBudget x (B s).initialError (B s).rowError -
      errorBudget x (J s).initialError (J s).rowError ≤
      (∫ z, f z ∂(B s).comparisonLaw x obs) - (∫ z, f z ∂(J s).comparisonLaw x obs) := by
  intro s hs
  have hb := (B s).score hx obs hm f hf h0 h1
  have hj := (J s).score hx obs hm f hf h0 h1
  have hh := separate_margin hb hj
  linarith [gap s hs]

end WindowComparison
end PermanssonResearch.ContinuousTime
