import PermanssonResearch.ContinuousTime.SelectedClassOccupation
import PermanssonResearch.ContinuousTime.Persistence
import PermanssonLean.Regime.Permansson

/-! Typed extensions of the existing exact GR and admissible-intervention PR for
finite descriptors and almost-sure atomwise calendar occupation. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Filter Set PermanssonLean RegimeSpecification
open scoped Topology

variable {S X A H : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]
variable [MeasurableSpace H] [Fintype H] [DecidableEq H] [MeasurableSingletonClass H]
variable (r : PositiveRate) (M : StrategicWorldModel S X A) (spec : RegimeSpecification (JointState S X) H)

/-- Pathwise definition of the calendar probability of each descriptor atom.
The original basin, target and discrete well-posedness requirements remain explicit. -/
def HasCalendarOccupation (μ : ProbabilityMeasure (JointState S X)) : Prop :=
  ∀ᵐ p ∂clockSkeletonLaw M μ.toMeasure, ∀ h : H,
    Tendsto (fun t => (clockOf r p.1).elapsedScore p.2 (fun y => if spec.descriptor y = h then 1 else 0) t / t)
      atTop (𝓝 (spec.target.toMeasure.real {h}))

variable [TopologicalSpace S] [TopologicalSpace X]

def IsExactCalendarRegime (m : Measure (JointState S X)) : Prop :=
  IsExactGeneratedRegime M spec m ∧ ∀ μ, IsAdmissibleInitialLaw spec μ → HasCalendarOccupation r M spec μ

omit [MeasurableSingletonClass H] in
/-- A class descriptor eventually taking the frozen target's atom values yields a
calendar exact GR when the existing typed model already satisfies its exact GR. -/
theorem exact_calendar_of_eventual_descriptor (m : Measure (JointState S X))
    (base : IsExactGeneratedRegime M spec m)
    (eventual : ∀ μ : ProbabilityMeasure (JointState S X), IsAdmissibleInitialLaw spec μ → ∀ h : H,
      ∀ᵐ z ∂M.pathLaw μ.toMeasure, ∃ N, ∀ k ≥ N,
        (if spec.descriptor (z k) = h then (1:ℝ) else 0) = spec.target.toMeasure.real {h}) :
    IsExactCalendarRegime r M spec m := by
  refine ⟨base, fun μ hμ => ae_all_iff.mpr fun h => ?_⟩
  exact actual_class_occupation r _ _ (fun _ => spec.target.toMeasure.real {h}) (eventual μ hμ h)

section Constitution
variable {Z C : Type*}

/-- A calendar property receives the complete timed visible trajectory law sampled
from the same independent rate clock under baseline and strategic intervention. -/
noncomputable def clockProperty (r : PositiveRate) (φ : ProbabilityMeasure (ℝ → JointState S X) → Z) :
    RegimePropertyMap (JointState S X) Z := fun P =>
  φ (⟨(uniformSequence.prod P.toMeasure).map (fun p t => visibleAt r t p),
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval (measurable_visibleAt r)).aemeasurable).mpr inferInstance⟩)

def IsCalendarPermanssonRelative (m : Measure (JointState S X)) (F : InterventionFamily M C)
    (J : AdmissibleStrategicIntervention F) (D : ConstitutiveComparisonSet M spec)
    (φ : ProbabilityMeasure (ℝ → JointState S X) → Z) : Prop :=
  IsExactCalendarRegime r M spec m ∧ ∀ y ∈ D.states,
    φ ⟨timedPathLaw r M (Measure.dirac y), inferInstance⟩ ≠
      φ ⟨timedPathLaw r J.intervention.apply (Measure.dirac y), inferInstance⟩

omit [Fintype H] [MeasurableSingletonClass H] in
/-- Exact correspondence for the explicit pullback of a real-time property. -/
theorem calendar_PR_iff (m : Measure (JointState S X)) (F : InterventionFamily M C)
    (J : AdmissibleStrategicIntervention F) (D : ConstitutiveComparisonSet M spec)
    (φ : ProbabilityMeasure (ℝ → JointState S X) → Z) :
    IsCalendarPermanssonRelative r M spec m F J D φ ↔
      IsExactCalendarRegime r M spec m ∧ IsStrategicallyConstitutive M spec F (clockProperty r φ) D J := Iff.rfl

end Constitution
end PermanssonResearch.ContinuousTime
