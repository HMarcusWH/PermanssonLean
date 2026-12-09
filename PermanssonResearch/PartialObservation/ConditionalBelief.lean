import PermanssonResearch.PartialObservation.ObservationKernel
import Mathlib.Probability.Kernel.Disintegration.Unique

open MeasureTheory ProbabilityTheory
namespace PermanssonResearch.PartialObservation
noncomputable section

/-- The evaluation σ-algebra on probability laws. -/
abbrev Belief (Y : Type*) [MeasurableSpace Y] := {μ : Measure Y // IsProbabilityMeasure μ}

variable {C Y O : Type*} [MeasurableSpace C] [MeasurableSpace Y] [MeasurableSpace O]

def prior : Kernel (Belief Y) Y := ⟨Subtype.val, measurable_subtype_coe⟩

instance : IsMarkovKernel (prior (Y := Y)) := ⟨fun b => b.property⟩

/-- Start with the prior draw and control, propagate the hidden state, then observe. -/
def joint (K : Kernel (C × Y) Y) (sensor : Kernel (C × Y) O) :
    Kernel (Belief Y × C) (O × Y) :=
  markedStep K sensor ∘ₖ
    ((Kernel.deterministic Prod.snd measurable_snd).prod (prior.prodMkRight C))

instance joint_markov (K : Kernel (C × Y) Y) (sensor : Kernel (C × Y) O)
    [IsMarkovKernel K] [IsMarkovKernel sensor] : IsMarkovKernel (joint K sensor) := by
  unfold joint
  infer_instance

variable [StandardBorelSpace Y] [Nonempty Y]
  [MeasurableSpace.CountableOrCountablyGenerated (Belief Y × C) O]
  (R : Kernel (Belief Y × C) (O × Y)) [IsMarkovKernel R]

/-- The kernel disintegration gives a single jointly measurable choice in b, c, o. -/
def posterior (p : (Belief Y × C) × O) : Belief Y := ⟨R.condKernel p, inferInstance⟩

theorem measurable_posterior : Measurable (posterior R) :=
  R.condKernel.measurable.subtype_mk

theorem disintegrate : R.fst ⊗ₖ R.condKernel = R := R.disintegrate _

def beliefTransition : Kernel (Belief Y × C) (Belief Y) :=
  (Kernel.id.prod R.fst).map (posterior R)

instance : IsMarkovKernel (beliefTransition R) :=
  Kernel.IsMarkovKernel.map _ (measurable_posterior R)

theorem beliefTransition_apply (p : Belief Y × C) :
    beliefTransition R p = (R.fst p).map (fun o => posterior R (p,o)) := by
  have hm : Measurable (fun o => posterior R (p,o)) := (measurable_posterior R).comp measurable_prodMk_left
  ext s hs
  rw [beliefTransition, Kernel.map_apply' _ (measurable_posterior R) _ hs,
    Kernel.id_prod_apply' _ _ (measurable_posterior R hs),
    Measure.map_apply hm hs]
  rfl

/-- Any finite disintegrating version agrees for the actual observation law at this input. -/
theorem posterior_ae (V : Kernel ((Belief Y × C) × O) Y) [IsMarkovKernel V]
    (hV : R.fst ⊗ₖ V = R) (p : Belief Y × C) :
    ∀ᵐ o ∂(R.fst p), V (p,o) = R.condKernel (p,o) :=
  eq_condKernel_of_kernel_eq_compProd hV p

theorem belief_law_version_invariant (V : Kernel ((Belief Y × C) × O) Y) [IsMarkovKernel V]
    (hV : R.fst ⊗ₖ V = R) (p : Belief Y × C) :
    (R.fst p).map (fun o => (⟨V (p,o), inferInstance⟩ : Belief Y)) =
      beliefTransition R p := by
  rw [beliefTransition_apply]
  apply Measure.map_congr
  filter_upwards [posterior_ae R V hV p] with o ho using Subtype.ext ho

variable {H : Type*} [MeasurableSpace H]

/-- Pull back a single posterior version along the measurable current-history belief/action map. -/
def historyPosterior (f : H → Belief Y × C) (hf : Measurable f) : Kernel (H × O) Y :=
  R.condKernel.comap (fun q => (f q.1,q.2)) ((hf.comp measurable_fst).prodMk measurable_snd)

instance (f : H → Belief Y × C) (hf : Measurable f) : IsMarkovKernel (historyPosterior R f hf) := by
  unfold historyPosterior
  infer_instance

theorem history_factorization (f : H → Belief Y × C) (hf : Measurable f) :
    R.fst.comap f hf ⊗ₖ historyPosterior R f hf = R.comap f hf := by
  ext h s hs
  have heq := congrArg (fun (Q : Kernel (Belief Y × C) (O × Y)) => Q (f h) s)
    (disintegrate R)
  rw [Kernel.compProd_apply hs] at heq
  rw [Kernel.compProd_apply hs]
  exact heq

/-- Under any current history law, posterior updating at the realized control/observation
disintegrates the actual next history and hidden endpoint jointly. H may include the
randomized action draw. The observation can have a nonatomic law. -/
theorem next_history_hidden_law (μ : Measure H) (f : H → Belief Y × C) (hf : Measurable f) :
    (μ ⊗ₘ R.comap f hf).map MeasurableEquiv.prodAssoc.symm =
      (μ ⊗ₘ R.fst.comap f hf) ⊗ₘ historyPosterior R f hf := by
  rw [← history_factorization R f hf, Measure.compProd_assoc]

end
end PermanssonResearch.PartialObservation
