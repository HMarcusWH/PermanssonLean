import PermanssonResearch.Composition.BeliefResidenceComposition

/-! Neutral literal residence separators. These check trace semantics;
the actual-law optimality bridge is generic and is not a numeric solver. -/

namespace PermanssonResearch.Composition.BeliefResidenceFixture

open PermanssonResearch.ReverseSolver
open FiniteMonitor
open PermanssonResearch.Composition

abbrev target (y : Fin 2) : Prop := y = 0

def splitTrace : List (Unit × Fin 2) := [((), 1), ((), 0), ((), 0)]
def completedTrace : List (Unit × Fin 2) := [((), 0), ((), 1)]
def endpointTrace : List (Unit × Fin 2) := [((), 0)]

theorem retry_separator_checked :
    checkTraceEvent .retryable target 2 1 0 splitTrace true = true := by
  decide +kernel

theorem first_separator_checked :
    checkTraceEvent .firstEntry target 2 1 0 splitTrace false = true := by
  decide +kernel

theorem time_zero_checked :
    checkTraceEvent .retryable target 0 0 0 ([] : List (Unit × Fin 2)) true = true ∧
    checkTraceEvent .firstEntry target 0 0 0 ([] : List (Unit × Fin 2)) true = true := by
  constructor <;> decide +kernel

theorem time_zero_outside_checked :
    checkTraceEvent .retryable target 0 0 1 ([] : List (Unit × Fin 2)) false = true ∧
    checkTraceEvent .firstEntry target 0 0 1 ([] : List (Unit × Fin 2)) false = true := by
  constructor <;> decide +kernel

theorem completed_then_exit_checked :
    checkTraceEvent .retryable target 1 1 0 completedTrace true = true ∧
    checkTraceEvent .firstEntry target 1 1 0 completedTrace true = true := by
  constructor <;> decide +kernel

theorem endpoint_only_rejected :
    checkTraceEvent .retryable target 0 1 1 endpointTrace true = false := by
  decide +kernel

theorem wrong_length_rejected :
    checkTraceEvent .retryable target 1 1 0 splitTrace true = false := by
  decide +kernel

theorem actual_monitor_separator :
    (compactResidenceMonitor target 1).accept
      (FiniteMonitor.run (compactResidenceMonitor target 1).toMonitor 0 0
        ((compactResidenceMonitor target 1).initial 0) splitTrace).2 = true ∧
    (firstEntryMonitor target 2 1).accept
      (FiniteMonitor.run (firstEntryMonitor target 2 1).toMonitor 0 0
        ((firstEntryMonitor target 2 1).initial 0) splitTrace).2 = false := by
  exact ⟨checked_retry_trace target 2 1 0 splitTrace true retry_separator_checked,
    checked_first_trace target 2 1 0 splitTrace false first_separator_checked⟩

end PermanssonResearch.Composition.BeliefResidenceFixture
