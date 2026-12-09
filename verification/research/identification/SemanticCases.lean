import PermanssonResearch.Identification.CompatibleModelSet
import PermanssonResearch.Identification.FiniteCoverage
import PermanssonResearch.PartialObservation.BeliefBellman
import PermanssonResearch.PartialObservation.FiniteBeliefCorrespondence
import PermanssonResearch.ReverseSolver.ReachableCompletionBeliefFixture
import PermanssonResearch.Composition.ObserveFirstResidence

open PermanssonResearch.PartialObservation
open PermanssonResearch.Identification

/- A tied pair of negative numeric actions selects the first occurrence; zero was never a candidate. -/
example : best (fun _ : Bool => fun _ : Unit => (-3 : ℝ)) false [true,false] () = (-3,true) := by
  norm_num [best]

/- Opposite signs on a completely enumerated observational fiber need not yield a zero witness. -/
example : effects (Finset.univ : Finset Bool) ({()} : Finset Unit)
    (fun b _ => if b then (1:ℝ) else -1) = {1,-1} := by
  ext x
  simp [mem_effects, Bool.exists_bool, eq_comm, or_comm]

section
open MeasureTheory PermanssonResearch.ReverseSolver.Belief
open PermanssonResearch.ReverseSolver.ReachableCompletionBelief

/- The original two-action, constant-observation machine sets its hidden flag to the selected
action. Both marks have one value; the general prior-to-joint kernel gives each correct atom. -/
example (c : Bool) :
    joint (PermanssonResearch.PartialObservation.Finite.transition model 0) (PermanssonResearch.PartialObservation.Finite.sensor model 0) (PermanssonResearch.PartialObservation.Finite.law initial,c) {((),c)} = 1 := by
  rw [Finite.finite_joint, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Model.jointStep_atom]
  cases c <;> norm_num [model, initial, Distribution.pure, Fintype.sum_bool]

/- For all horizons the selected finite policy has at least the true reward of the fair policy
on this monitored machine. The hidden terminal flag need not be visible. -/
example (n : ℕ) :
    (∫ q, (if Model.terminal n q.1 q.2 then (1:ℝ) else 0)
      ∂(model.chronologicalLaw n 0 initial (policy.unfold n 0 [])).pmf.toMeasure) ≤
    ∫ q, (if Model.terminal n q.1 q.2 then (1:ℝ) else 0)
      ∂(model.chronologicalLaw n 0 initial
        ((model.optimalTree (fun z => if z then 1 else 0) n 0 initial).behavioral n)).pmf.toMeasure :=
  finite_selected_law model (fun z => if z then 1 else 0) n 0 initial [] policy
end

/- Finite control receipts and observational countermodels depend only on standard axioms. -/
#print axioms PermanssonResearch.PartialObservation.controlledHidden_markov
#print axioms PermanssonResearch.PartialObservation.next_history_hidden_law
#print axioms PermanssonResearch.PartialObservation.belief_law_version_invariant
#print axioms PermanssonResearch.PartialObservation.hidden_conditional_step
#print axioms PermanssonResearch.PartialObservation.finite_selected_law
#print axioms PermanssonResearch.PartialObservation.policyReturn_le_value
#print axioms PermanssonResearch.PartialObservation.selected_attains
#print axioms PermanssonResearch.Identification.mediation_not_identified
#print axioms PermanssonResearch.Identification.zero_gap_iff
#print axioms PermanssonResearch.Identification.categorical_exclusion_le
#print axioms PermanssonResearch.Identification.covered_model_bound
#print axioms PermanssonResearch.PartialObservation.chronology_intertwines
#print axioms PermanssonResearch.PartialObservation.physical_path_eq
#print axioms PermanssonResearch.PartialObservation.physical_optimal_bound
#print axioms PermanssonResearch.PartialObservation.physical_attained
#print axioms PermanssonResearch.PartialObservation.Finite.finite_joint
#print axioms PermanssonResearch.PartialObservation.Finite.finite_posterior_ae
#print axioms PermanssonResearch.PartialObservation.Finite.observe_first_initial
#print axioms PermanssonResearch.PartialObservation.Finite.observe_first_successor
#print axioms PermanssonResearch.ReverseSolver.Belief.monitored_history_attained
#print axioms PermanssonResearch.Composition.ObserveFirstResidence.hidden_event_probability
