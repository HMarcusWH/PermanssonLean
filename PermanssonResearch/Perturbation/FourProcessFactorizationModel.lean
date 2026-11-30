import PermanssonResearch.StrategicWorld.DeterministicOrbit
import PermanssonResearch.Perturbation.FiniteOccupationFactorization

/-! M-04 / A-04. Neutral finite deterministic four-process fixture.
The strategic coordinate has distance 2, the world coordinate distance 1.
Both models use literally the same physical kernel and action replacement.
No source theorem is weakened. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace PermanssonResearch.Perturbation.FourProcessFactorization
open PermanssonLean PermanssonResearch.StrategicWorld
set_option autoImplicit false
noncomputable section

inductive Phase
  | low | high
  deriving DecidableEq, Inhabited

inductive Bit
  | zero | one
  deriving DecidableEq, Inhabited

/-- Explicit enumerations avoid the pinned compiler's generated finite-type
proof reduction failure; both original two-element domains are retained. -/
instance phaseFintype : Fintype Phase where
  elems := {.low, .high}
  complete p := by cases p <;> simp

instance bitFintype : Fintype Bit where
  elems := {.zero, .one}
  complete b := by cases b <;> simp

instance : MetricSpace Phase where
  dist x y := if x = y then 0 else 2
  dist_self _ := by simp
  dist_comm x y := by cases x <;> cases y <;> simp
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_cases hxy : x = y
    · exact hxy
    · simp [hxy] at h

instance : MetricSpace Bit where
  dist x y := if x = y then 0 else 1
  dist_self _ := by simp
  dist_comm x y := by cases x <;> cases y <;> simp
  dist_triangle x y z := by cases x <;> cases y <;> cases z <;> norm_num
  eq_of_dist_eq_zero := by
    intro x y h
    by_cases hxy : x = y
    · exact hxy
    · simp [hxy] at h

instance : MeasurableSpace Phase := ⊤
instance : MeasurableSpace Bit := ⊤
instance : DiscreteMeasurableSpace Phase := ⟨fun _ => trivial⟩
instance : DiscreteMeasurableSpace Bit := ⟨fun _ => trivial⟩

theorem phase_dist (x y : Phase) : dist x y = if x = y then 0 else 2 := rfl
theorem bit_dist (x y : Bit) : dist x y = if x = y then 0 else 1 := rfl

abbrev Y := JointState Phase Bit
def z0 : Y := (.low,.zero)
def z1 : Y := (.high,.one)
def phaseBit : Phase → Bit
  | .low => .zero
  | .high => .one

/-- false = reset, true = trigger. The flag p selects the perturbed U. -/
def worldFn (i : WorldInput Phase Bit Bool) : Bit :=
  if i.2 then phaseBit i.1.1 else .zero

def updateFn (p : Bool) (i : UpdateInput Phase Bit Bool) : Phase :=
  if i.1.2 then (if p then i.1.1.1 else .high) else .low

def world : Kernel (WorldInput Phase Bit Bool) Bit :=
  Kernel.deterministic worldFn (measurable_of_finite _)

def model (p a : Bool) : StrategicWorldModel Phase Bit Bool where
  generator := {
    action := Kernel.const _ (Measure.dirac a)
    action_isMarkov := inferInstance
    update := Kernel.deterministic (updateFn p) (measurable_of_finite _)
    update_isMarkov := inferInstance }
  world := world
  world_isMarkov := by unfold world; infer_instance

/-- Keep the constant action-selection target transparent at dependent
replacement projections; the family body and admissibility are unchanged. -/
abbrev family (p : Bool) : InterventionFamily (model p false) Unit where
  targetOf _ := .actionSelection
  admissible _ _ := True

def replacement : InterventionReplacement Phase Bit Bool .actionSelection :=
  ⟨Kernel.const _ (Measure.dirac true), inferInstance⟩

def J (p : Bool) : AdmissibleStrategicIntervention (family p) where
  intervention := { component := (), replacement := replacement }
  accepted := by trivial
  strategic := by simp [TypedIntervention.IsStrategic, family]

theorem intervention_applied (p : Bool) :
    (J p).intervention.apply = model p true := rfl

/-- Project the literal common replacement in its fixed target type before
comparing interventions whose baseline model indices differ. -/
theorem J_replacement_eq (p : Bool) :
    (show InterventionReplacement Phase Bit Bool .actionSelection from
      (J p).intervention.replacement) = replacement := by
  rfl

theorem matched_action_replacement :
    (J false).intervention.replacement = (J true).intervention.replacement := by
  exact (J_replacement_eq false).trans (J_replacement_eq true).symm

theorem update_held_fixed (p : Bool) :
    (J p).intervention.apply.generator.update = (model p false).generator.update := by
  change (applyReplacement (model p false) .actionSelection replacement).generator.update =
    (model p false).generator.update
  exact applyReplacement_actionSelection_update (model p false) replacement

theorem four_models_same_physical :
    (model false false).world = (model true false).world ∧
    (J false).intervention.apply.world = (model false false).world ∧
    (J true).intervention.apply.world = (model true false).world :=
  ⟨rfl,(J false).world_eq,(J true).world_eq⟩

def step (p a : Bool) (y : Y) : Y :=
  if a then (if p then y.1 else .high, phaseBit y.1) else z0

def terminal (p a : Bool) (y : Y) : Y :=
  if a then (if p then (y.1,phaseBit y.1) else z1) else z0

/-- Equality of entire actual induced row measures. -/
theorem actual_four_process_rows (p a : Bool) (y : Y) :
    (model p a).inducedKernel y = Measure.dirac (step p a y) := by
  have hh := inducedKernel_eq_dirac_of_deterministic (model p a)
    (fun _ => a) worldFn (updateFn p)
    (fun _ => by simp [model, Kernel.const_apply])
    (fun _ => by simp [model,world,Kernel.deterministic_apply])
    (fun _ => by simp [model,Kernel.deterministic_apply]) y
  cases a <;> simpa [step,worldFn,updateFn,z0] using hh

theorem baseline_kernel_eq :
    (model false false).inducedKernel = (model true false).inducedKernel := by
  apply Kernel.ext
  intro y
  rw [actual_four_process_rows,actual_four_process_rows]; rfl

theorem step_twice (p a : Bool) (y : Y) :
    step p a (step p a y) = terminal p a y := by
  rcases y with ⟨s,x⟩
  cases p <;> cases a <;> cases s <;> cases x <;> rfl

theorem terminal_fixed (p a : Bool) (y : Y) :
    step p a (terminal p a y) = terminal p a y := by
  rcases y with ⟨s,x⟩
  cases p <;> cases a <;> cases s <;> cases x <;> rfl

theorem orbit_tail (p a : Bool) (y : Y) (n : ℕ) :
    detOrbit (step p a) y (2+n) = terminal p a y := by
  induction n with
  | zero => exact step_twice p a y
  | succ n ih =>
      rw [show 2 + (n+1) = (2+n)+1 by omega,detOrbit_succ,ih,terminal_fixed]

theorem actual_pathLaw (p a : Bool) (y : Y) :
    (model p a).pathLaw (Measure.dirac y) =
      Measure.dirac (detOrbit (step p a) y) :=
  pathLaw_dirac_of_deterministic (model p a) (step p a)
    (actual_four_process_rows p a) y

theorem original_treatment_step_lipschitz (y z : Y) :
    dist (step false true y) (step false true z) ≤ (1/2 : ℝ) * dist y z := by
  rcases y with ⟨s,x⟩
  rcases z with ⟨t,w⟩
  cases s <;> cases x <;> cases t <;> cases w <;>
    norm_num [step,phaseBit,Prod.dist_eq,phase_dist,bit_dist]

theorem treatment_step_defect (y : Y) :
    dist (step false true y) (step true true y) ≤ (2 : ℝ) := by
  rcases y with ⟨s,x⟩
  cases s <;> cases x <;>
    norm_num [step,phaseBit,Prod.dist_eq,phase_dist,bit_dist]

end
end PermanssonResearch.Perturbation.FourProcessFactorization
