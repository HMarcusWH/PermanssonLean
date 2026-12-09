import PermanssonResearch.PartialObservation.ConditionalBelief
import Mathlib.Probability.Kernel.Composition.MeasureComp
import PermanssonResearch.ReverseSolver.BeliefChronology

open MeasureTheory ProbabilityTheory
namespace PermanssonResearch.PartialObservation
noncomputable section
variable {H C O Y : Type*} [MeasurableSpace H] [MeasurableSpace C] [MeasurableSpace O]
    [MeasurableSpace Y]

/-- A finite discrete common menu supplies joint evaluation measurability automatically. -/
theorem finite_control_measurable {S X A : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace A] [Finite C] [MeasurableSingletonClass C]
    (M : C → PermanssonLean.StrategicWorldModel S X A) :
    Measurable (fun p : C × (S × X) => (M p.1).inducedKernel p.2) :=
  measurable_from_prod_countable_right (fun c => (M c).inducedKernel.measurable)

/-- The sensor records a mark after the transition. Marginalizing the mark recovers
the same physical kernel, including when a different observation channel is installed. -/
theorem hidden_marginal (K : Kernel (C × Y) Y) (sensor : Kernel (C × Y) O)
    [IsMarkovKernel K] [IsMarkovKernel sensor] : (markedStep K sensor).snd = K := by
  rw [markedStep, Kernel.snd_comp, Kernel.snd_prod, Kernel.deterministic_comp_eq_map, ← Kernel.snd_eq]
  exact Kernel.snd_prod (Kernel.deterministic (Prod.fst : C × Y → C) measurable_fst) K

theorem initial_hidden_marginal (sensor : Kernel Y O) [IsMarkovKernel sensor] :
    (initialObservation sensor).snd = Kernel.id := Kernel.snd_prod _ _

/-- At time n sample the control from observed history only, evolve the hidden state,
sample the new mark, then update the observable history. The history update never sees Y. -/
def chronologicalStep (policy : Kernel H C) (K : Kernel (C × Y) Y) (sensor : Kernel (C × Y) O)
    (append : (H × C) × O → H) : Kernel (H × Y) (H × Y) :=
  let choose : Kernel (H × Y) ((H × Y) × C) := Kernel.id.prod (policy.prodMkRight Y)
  let retain : Kernel ((H × Y) × C) (H × C) :=
    Kernel.deterministic (fun p => (p.1.1,p.2)) (measurable_fst.fst.prodMk measurable_snd)
  let move := (markedStep K sensor).comap (fun p : (H × Y) × C => (p.2,p.1.2))
    (measurable_snd.prodMk measurable_fst.snd)
  ((retain.prod move) ∘ₖ choose).map (fun p => (append (p.1,p.2.1),p.2.2))

theorem chronologicalStep_markov (policy : Kernel H C) (K : Kernel (C × Y) Y)
    (sensor : Kernel (C × Y) O) [IsMarkovKernel policy] [IsMarkovKernel K] [IsMarkovKernel sensor]
    (append : (H × C) × O → H) (ha : Measurable append) :
    IsMarkovKernel (chronologicalStep policy K sensor append) := by
  unfold chronologicalStep
  apply Kernel.IsMarkovKernel.map
  exact (ha.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

/-- Pre-update hidden law at every finite stage with all control and observation randomization
already integrated against the independently specified chronological transition. -/
def actual (initial : Measure (H × Y)) (steps : ℕ → Kernel (H × Y) (H × Y)) :
    ℕ → Measure (H × Y)
  | 0 => initial
  | n+1 => steps n ∘ₘ actual initial steps n

instance actual_prob (initial : Measure (H × Y)) [IsProbabilityMeasure initial]
    (steps : ℕ → Kernel (H × Y) (H × Y)) [∀ n, IsMarkovKernel (steps n)] (n : ℕ) :
    IsProbabilityMeasure (actual initial steps n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure initial)
  | succ n ih => unfold actual; infer_instance

/-- The disintegration of the current actual law, propagated by the physical next step,
reconstructs the next joint observable-history/hidden-state law. -/
theorem hidden_conditional_step [StandardBorelSpace Y] [Nonempty Y]
    (initial : Measure (H × Y)) [IsProbabilityMeasure initial]
    (steps : ℕ → Kernel (H × Y) (H × Y)) [∀ n, IsMarkovKernel (steps n)] (n : ℕ) :
    steps n ∘ₘ ((actual initial steps n).fst ⊗ₘ (actual initial steps n).condKernel) =
      actual initial steps (n+1) := by
  rw [Measure.disintegrate]
  rfl

section Finite
open ReverseSolver.Belief
variable {Z D E : Type*} [Fintype Z] [Fintype D] [Fintype E] [Nonempty D]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]

omit [Nonempty D] [MeasurableSpace Z] [MeasurableSingletonClass Z] in
/-- Exact factorization including impossible branches, using the existing finite after-transition law. -/
theorem finite_mark_factorization (M : Model Z D E) (t : ℕ) (b : Distribution Z) (c : D)
    (o : E) (z : Z) :
    (M.jointStep t b c).pmf (o,z) =
      ENNReal.ofReal (M.branchMass t b c o * (M.posterior t b c o).weight z) := by
  rw [M.posterior_cancel]
  rfl

/-- Selected actual chronology dominates each real randomized observation-history policy. -/
theorem finite_selected_law (M : Model Z D E) (R : Z → ℝ) (n t : ℕ)
    (b : Distribution Z) (h : List (D × E)) (σ : ObservationPolicy D E) :
    (∫ q, R (Model.terminal n q.1 q.2)
      ∂(M.chronologicalLaw n t b (σ.unfold n t h)).pmf.toMeasure) ≤
    ∫ q, R (Model.terminal n q.1 q.2)
      ∂(M.chronologicalLaw n t b ((M.optimalTree R n t b).behavioral n)).pmf.toMeasure := by
  rw [M.observationTree_attains]
  exact M.observationHistory_dominated R n t b h σ
end Finite
end
end PermanssonResearch.PartialObservation
