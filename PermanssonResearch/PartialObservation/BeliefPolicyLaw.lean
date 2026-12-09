import PermanssonResearch.PartialObservation.BeliefBellman
import PermanssonResearch.PartialObservation.ObservedChronologicalLaw
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Behavioral policies see the observable record and its recursively computed posterior.
The next posterior is pushed forward from the actual observation marginal after each action. -/
open MeasureTheory ProbabilityTheory
namespace PermanssonResearch.PartialObservation
noncomputable section

variable {H C O Y : Type*} [MeasurableSpace H] [MeasurableSpace C] [MeasurableSpace O]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace.CountableOrCountablyGenerated (Belief Y × C) O]

abbrev Record (H Y : Type*) [MeasurableSpace Y] := H × Belief Y

def input (q : Record H Y × C) : Belief Y × C := (q.1.2,q.2)

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem measurable_input : Measurable (input : Record H Y × C → Belief Y × C) :=
  measurable_fst.snd.prodMk measurable_snd

variable (R : Kernel (Belief Y × C) (O × Y)) [IsMarkovKernel R]
    (append : (H × C) × O → H)

def advance (q : (Record H Y × C) × O) : Record H Y :=
  (append ((q.1.1.1,q.1.2),q.2),posterior R (input q.1,q.2))

theorem measurable_advance (ha : Measurable append) : Measurable (advance R append) :=
  (ha.comp ((measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk measurable_snd)).prodMk
    ((measurable_posterior R).comp ((measurable_input.comp measurable_fst).prodMk measurable_snd))

/-- The selected control is held fixed and the mark is drawn from its actual predictive law. -/
def actionRecord : Kernel (Record H Y × C) (Record H Y) :=
  (Kernel.id.prod (R.fst.comap input measurable_input)).map (advance R append)

theorem actionRecord_markov (ha : Measurable append) : IsMarkovKernel (actionRecord R append) :=
  Kernel.IsMarkovKernel.map _ (measurable_advance R append ha)

theorem map_record (ha : Measurable append) (q : Record H Y × C) :
    (actionRecord R append q).map Prod.snd = beliefTransition R (input q) := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs, actionRecord,
    Kernel.map_apply' _ (measurable_advance R append ha) _ (measurable_snd hs),
    Kernel.id_prod_apply' _ _ (measurable_advance R append ha (measurable_snd hs)),
    beliefTransition_apply]
  have hm : Measurable (fun o => posterior R (input q,o)) :=
    (measurable_posterior R).comp measurable_prodMk_left
  rw [Measure.map_apply hm hs]
  rfl

/-- All fresh policy randomization is conditionally independent of the hidden draw given the record. -/
def behavioralStep (π : Kernel (Record H Y) C) : Kernel (Record H Y) (Record H Y) :=
  actionRecord R append ∘ₖ (Kernel.id.prod π)

theorem behavioralStep_markov (ha : Measurable append) (π : Kernel (Record H Y) C) [IsMarkovKernel π] :
    IsMarkovKernel (behavioralStep R append π) := by
  have := actionRecord_markov R append ha
  unfold behavioralStep
  infer_instance

/-- Finite-horizon upper bound for every real randomized, observable-history policy, with
the action-wise projection law derived from the actual observation and posterior kernels. -/
theorem behavioral_upper (ha : Measurable append) (π : ℕ → Kernel (Record H Y) C) [∀ n, IsMarkovKernel (π n)]
    (u : Belief Y → ℝ) (hu : Measurable u) (D : ℝ) (hd : ∀ b, ‖u b‖ ≤ D)
    (seed : C) (menu : List C) (full : ∀ c, c = seed ∨ c ∈ menu) (n : ℕ) :
    ∀ x : Record H Y, policyReturn (fun j => behavioralStep R append (π j)) (u ∘ Prod.snd) n x
      ≤ value (beliefTransition R) u seed menu n x.2 := by
  let T := beliefTransition R
  let step := fun j => behavioralStep R append (π j)
  let : ∀ j, IsMarkovKernel (step j) := fun j => behavioralStep_markov R append ha (π j)
  have := actionRecord_markov R append ha
  induction n with
  | zero => intro x; exact le_rfl
  | succ n ih =>
    intro x
    let V := value T u seed menu n
    have hm : Measurable V := measurable_value T hu seed menu n
    have hv (b) : ‖V b‖ ≤ D := value_bounded T u seed menu D hd n b
    have hret := measurable_return step (hu.comp measurable_snd) n
    have bound := return_bounded step (fun x : Record H Y => hd x.2) n
    let f := policyReturn step (u ∘ Prod.snd) n
    have hi : Integrable f (step n x) := (integrable_const D).mono' hret.aestronglyMeasurable
      (Filter.Eventually.of_forall bound)
    change (∫ x', f x' ∂step n x) ≤ _
    rw [show step n = actionRecord R append ∘ₖ (Kernel.id.prod (π n)) from rfl, Kernel.integral_comp hi]
    have hgraph : (Kernel.id.prod (π n)) x = ((π n) x).map (Prod.mk x) := by
      ext s hs
      rw [Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]
    rw [hgraph, integral_map measurable_prodMk_left.aemeasurable hret.stronglyMeasurable.integral_kernel.aestronglyMeasurable]
    let mx := value T u seed menu (n+1) x.2
    have hg : Measurable (fun c => ∫ z, f z ∂actionRecord R append (x,c)) :=
      hret.stronglyMeasurable.integral_kernel.measurable.comp measurable_prodMk_left
    have hgint : Integrable (fun c => ∫ z, f z ∂actionRecord R append (x,c)) ((π n) x) :=
      (integrable_const D).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall (fun c => by
        simpa [f, Function.comp_def] using norm_integral_le_of_norm_le_const (μ := actionRecord R append (x,c))
          (Filter.Eventually.of_forall bound)))
    calc
      _ ≤ ∫ _ : C, mx ∂π n x := by
        apply integral_mono hgint (integrable_const _)
        intro c
        calc
          _ ≤ ∫ z : Record H Y, V z.2 ∂actionRecord R append (x,c) := by
            apply integral_mono _ _ ih
            · exact (integrable_const D).mono' hret.aestronglyMeasurable (Filter.Eventually.of_forall bound)
            · exact (integrable_const D).mono' (hm.comp measurable_snd).aestronglyMeasurable
                (Filter.Eventually.of_forall fun z => hv z.2)
          _ = stage T V c x.2 := by
            unfold stage
            rw [← integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
              map_record R append ha]
            rfl
          _ ≤ mx := best_upper _ _ _ _ _ (full c)
      _ = _ := by simp [mx, T]

/-- The selected control is a measurable observation policy on the same record as the alternatives. -/
def selectedControl (u : Belief Y → ℝ) (hu : Measurable u) (seed : C) (menu : List C) (n : ℕ) :
    Kernel (Record H Y) C :=
  Kernel.deterministic (fun x => greedy (beliefTransition R) u seed menu n x.2)
    ((measurable_greedy _ hu _ _ _).comp measurable_snd)

theorem behavioral_attained (ha : Measurable append) (u : Belief Y → ℝ) (hu : Measurable u)
    (seed : C) (menu : List C) (n : ℕ) :
    policyReturn (fun j => behavioralStep R append (selectedControl R u hu seed menu j))
      (u ∘ Prod.snd) n = (value (beliefTransition R) u seed menu n) ∘ Prod.snd := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    let T := beliefTransition R
    let V := value T u seed menu n
    have hm : Measurable V := measurable_value T hu seed menu n
    let c := greedy T u seed menu n x.2
    change (∫ x', policyReturn _ _ n x' ∂behavioralStep R append (selectedControl R u hu seed menu n) x) = _
    rw [ih]
    simp only [behavioralStep, selectedControl, Kernel.id, Kernel.deterministic_prod_deterministic,
      Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, id_eq]
    change (∫ x' : Record H Y, V x'.2 ∂actionRecord R append (x,c)) = _
    rw [← integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable, map_record R append ha]
    exact (best_attains (stage T V) seed menu x.2).symm

end
end PermanssonResearch.PartialObservation
