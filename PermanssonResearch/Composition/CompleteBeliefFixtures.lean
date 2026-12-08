import PermanssonResearch.Composition.CompleteBlindValue
import PermanssonResearch.Composition.BeliefFeasibilityFixtures

namespace PermanssonResearch.Composition.CompleteBeliefFixture
open PermanssonResearch.Composition
open PermanssonResearch.Composition.BeliefFeasibilityFixture
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem negative_root_and_blind :
    completeRootValue (obsInput false) options (reward (-1)) initial 2 = some (-1) ∧
    completeBlindValue (obsInput false) options (reward (-1)) 2 initial.weight = some (-1) := by
  constructor <;> decide +kernel

theorem absent_root_and_zero :
    completeRootValue (obsInput false) options (reward 0) mixed 2 = none ∧
    completeRootValue (obsInput true) options (reward 0) mixed 2 = some 0 := by
  constructor <;> decide +kernel

theorem absent_blind_and_gain :
    completeBlindValue (obsInput true) options (reward 0) 2 mixed.weight = none ∧
    completeObservationGain (obsInput true) options (reward 0) mixed 2 = none := by
  constructor <;> decide +kernel

theorem horizon_zero :
    completeRootValue (obsInput false) options (reward (-1)) mixed 0 = some (-1) ∧
    completeObservationGain (obsInput false) options (reward (-1)) mixed 0 = some 0 := by
  constructor <;> decide +kernel

def fixedRoots (a : Fin 2) (_ : Fin 3) : Belief.Tree (Fin 2) (Fin 3) 1 :=
  (a, fun _ => PUnit.unit)

/-- The two optimal trees have the same zero reward and different terminal laws. -/
theorem equal_values_different_laws :
    CompleteTreeChecks (obsInput false) options (reward 0) initial 1 (fixedRoots 0) 0 mixed.weight ∧
    CompleteTreeChecks (obsInput false) options (reward 0) initial 1 (fixedRoots 1) 0 initial.weight ∧
    ¬ CompleteTreeChecks (obsInput false) options (reward 0) initial 1 (fixedRoots 0) 0 initial.weight := by
  constructor
  · decide +kernel
  · constructor <;> decide +kernel

theorem negative_actual_attainment :
    ∃ roots : Fin 3 → Belief.Tree (Fin 2) (Fin 3) 2,
      RootLegal (obsInput false) initial options 2 (selectedPolicy 2 roots) ∧
      actualValue (obsInput false) initial (reward (-1)) 2 (selectedPolicy 2 roots) = -1 := by
  obtain ⟨roots, law, hc⟩ := completeRootValue_has_receipt (obsInput false) options
    (reward (-1)) initial 2 (-1) negative_root_and_blind.1
  obtain ⟨_, _, hl, hv, _⟩ := completeTreeChecks_sound (obsInput false) options
    (reward (-1)) initial 2 roots (-1) law options_exact hc
  exact ⟨roots, hl, by simpa using hv⟩

end PermanssonResearch.Composition.CompleteBeliefFixture
