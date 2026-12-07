import PermanssonResearch.Composition.BeliefContinuationFeasibility

/-! Neutral three-state, two-action separators using a genuine finite
rational source with disjoint menus and controlled P/U atoms. -/
namespace PermanssonResearch.Composition.BeliefFeasibilityFixture
open PermanssonResearch.Composition
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev sourceFeasible (x : Fin 3) (a : Fin 2) : Prop :=
  x = 0 ∨ (x = 1 ∧ a = 0) ∨ (x = 2 ∧ a = 1)

def sourceAlpha (x : Fin 3) (a : Fin 2) : ℚ :=
  if a = (if x = 2 then 1 else 0) then 1 else 0

def sourceWorld (x : Fin 3) (a : Fin 2) (xp : Fin 3) : ℚ :=
  if x = 0 ∧ a = 0 then (if xp = 0 then 0 else 1/2)
  else if xp = x then 1 else 0

def sourceInput : FiniteWorldInput 1 3 2 where
  feasible := fun _ x a => sourceFeasible x a
  alpha := fun _ x a => sourceAlpha x a
  world := fun _ x a xp => sourceWorld x a xp
  update := fun _ _ _ _ _ => 1
  alpha_nonneg := by decide +kernel
  alpha_zero_of_infeasible := by decide +kernel
  world_nonneg := by decide +kernel
  update_nonneg := by decide +kernel
  alpha_sum_one := by decide +kernel
  world_sum_one := by decide +kernel
  update_sum_one := by decide +kernel

def options (i : Fin 3) : Finset (Fin 2) :=
  Finset.univ.filter (fun a => sourceFeasible i a)

theorem options_exact : AdmittedExactly sourceInput options := by
  unfold AdmittedExactly
  simp only [sourceInput]
  decide +kernel

def likelihood (reveal : Bool) (x o : Fin 3) : ℚ :=
  if o = (if reveal && decide (x = 2) then 1 else 0) then 1 else 0

def obsInput (reveal : Bool) : RationalObservationInput 1 3 2 3 where
  worldInput := sourceInput
  likelihood := likelihood reveal
  likelihood_nonneg := by cases reveal <;> decide +kernel
  likelihood_sum_one := by cases reveal <;> decide +kernel

def initial : RationalBelief 1 3 where
  weight := fun y => if y.2 = 0 then 1 else 0
  nonneg := by decide +kernel
  sum_one := by decide +kernel

def mixed : RationalBelief 1 3 where
  weight := fun y => if y.2 = 0 then 0 else 1/2
  nonneg := by decide +kernel
  sum_one := by decide +kernel

def reward (r : ℚ) (_ : Joint 1 3) : ℚ := r

theorem immediately_both_legal :
    legalSet options initial.weight = ({0,1} : Finset (Fin 2)) := by
  decide +kernel

theorem dead_action_excluded :
    viableActions (obsInput false) options 1 initial.weight = ({1} : Finset (Fin 2)) := by
  decide +kernel

theorem source_root_feasible :
    rootFeasible (obsInput false) options initial 2 = true := by
  decide +kernel

theorem empty_common_menu :
    rootFeasible (obsInput false) options mixed 2 = false := by
  decide +kernel

theorem observed_without_blind :
    rootFeasible (obsInput true) options mixed 2 = true ∧
    blindFeasible (obsInput true) options 2 mixed.weight = false := by
  constructor <;> decide +kernel

theorem impossible_observation :
    continuationFeasible (obsInput false) options 2
      (observe (obsInput false) initial.weight (2 : Fin 3)) = true := by
  decide +kernel

theorem negative_value_separator :
    value (obsInput false) options (reward (-1)) 2 initial.weight = 0 ∧
    completeValue (obsInput false) options (reward (-1)) 2 initial.weight = some (-1) := by
  constructor <;> decide +kernel

theorem zero_value_not_infeasible :
    completeValue (obsInput false) options (reward 0) 2 initial.weight = some 0 ∧
    completeValue (obsInput false) options (reward 0) 2 mixed.weight = none := by
  constructor <;> decide +kernel

theorem no_actions_at_zero_horizon :
    rootFeasible (obsInput false) options mixed 0 = true := by
  decide +kernel

end PermanssonResearch.Composition.BeliefFeasibilityFixture
