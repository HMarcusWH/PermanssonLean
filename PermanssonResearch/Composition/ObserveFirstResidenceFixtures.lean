import PermanssonResearch.Composition.ObserveFirstResidence

/-! Neutral observe-first separators. The first Research sample is the
initial readout. Reading its successor as another physical step changes
the time-zero and deadline semantics. -/

namespace PermanssonResearch.Composition.ObserveFirstResidenceFixtures

open PermanssonResearch.ReverseSolver
open PermanssonResearch.Composition.ObserveFirstResidence
open PermanssonResearch.ApplicationBridge

abbrev Joint := BeliefTreeReceipt.Joint 1 2
abbrev target (z : Fin 2) : Prop := z = 0

def initialRead : Belief.Samples Joint (Fin 1) (Fin 1) 1 :=
  (0, 0, (0, 0), PUnit.unit)

/-- All readouts are identical. The physical path is 0,1,0,0. -/
def interrupted : Belief.Samples Joint (Fin 1) (Fin 1) 4 :=
  (0, 0, (0, 0), 0, 0, (0, 1), 0, 0, (0, 0), 0, 0, (0, 0), PUnit.unit)

theorem no_dummy_transition :
    physicalWord (ns := 1) (nx := 2) (na := 1) (no := 1) 0 initialRead.2.2.2 = [] ∧
      checkTraceEvent .firstEntry target 0 0 0 (physicalWord (ns := 1) (nx := 2) (na := 1) (no := 1) 0 initialRead.2.2.2) true = true := by
  constructor <;> decide +kernel

theorem hidden_retry_separator :
    checkTraceEvent .retryable target 2 1 0 (physicalWord 3 interrupted.2.2.2) true = true ∧
      checkTraceEvent .firstEntry target 2 1 0 (physicalWord 3 interrupted.2.2.2) false = true := by
  constructor <;> decide +kernel

end PermanssonResearch.Composition.ObserveFirstResidenceFixtures
