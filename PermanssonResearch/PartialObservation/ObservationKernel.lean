import PermanssonLean.StrategicWorld.InducedKernel
import Mathlib.Probability.Kernel.Composition.Prod

/-! A common intervention menu indexes typed strategic-world models. The sensor is
sampled after the induced transition and sees the new joint state and intervention. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PermanssonResearch.PartialObservation
noncomputable section

variable {S X A C Y O : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]
  [MeasurableSpace C] [MeasurableSpace Y] [MeasurableSpace O]

/-- Joint evaluation measurability is the exact premise required for a control-indexed family. -/
def controlledHidden (M : C → PermanssonLean.StrategicWorldModel S X A)
    (h : Measurable fun p : C × (S × X) => (M p.1).inducedKernel p.2) :
    Kernel (C × (S × X)) (S × X) := ⟨_, h⟩

instance controlledHidden_markov (M : C → PermanssonLean.StrategicWorldModel S X A) (h) :
    IsMarkovKernel (controlledHidden M h) where
  isProbabilityMeasure p := (M p.1).inducedKernel_isMarkov.isProbabilityMeasure p.2

/-- After the transition, sample the observation while retaining the realized successor. -/
def markedStep (K : Kernel (C × Y) Y) (sensor : Kernel (C × Y) O) :
    Kernel (C × Y) (O × Y) :=
  (sensor.prod (Kernel.deterministic Prod.snd measurable_snd)) ∘ₖ
    ((Kernel.deterministic Prod.fst measurable_fst).prod K)

instance markedStep_markov (K : Kernel (C × Y) Y) (sensor : Kernel (C × Y) O)
    [IsMarkovKernel K] [IsMarkovKernel sensor] : IsMarkovKernel (markedStep K sensor) := by
  unfold markedStep
  infer_instance

/-- Observe-first requires a separate initial sensor; this law retains the initial hidden state. -/
def initialObservation (initialSensor : Kernel Y O) : Kernel Y (O × Y) :=
  initialSensor.prod Kernel.id

/-- A policy sees past control/observation pairs only. All controls in C are feasible. -/
abbrev HistoryPolicy (C O : Type*) [MeasurableSpace C] [MeasurableSpace O] :=
  (n : ℕ) → Kernel (Fin n → C × O) C

end
end PermanssonResearch.PartialObservation
