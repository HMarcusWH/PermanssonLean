import PermanssonResearch.MultiAgent.EndogenousClockTransport
import PermanssonResearch.MultiAgent.ClockAutonomy
import PermanssonResearch.MultiAgent.MeasurableNatClockFixture

/-! M-03 separate original natural-clock reconciliation and finite endogenous
clock fixtures. The finite clock is a saturating Boolean counter, not an
unbounded counter. All fixtures are neutral mathematical examples.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace PermanssonResearch.MultiAgent.EndogenousClock.Fixture

open PermanssonLean
open PrivateClock (phase drop lift)
noncomputable section
set_option autoImplicit false

abbrev Y := JointState (GameState Unit Unit (Unit × Bool)) Bool
abbrev I := ClockInput Unit Unit Unit Bool Bool Bool Bool

def state (c x : Bool) : Y := (((),((),((),c))),x)

def input (c old b1 b2 realized : Bool) : I := ((state c old,(b1,b2)),realized)

def player (b : Bool) : PlayerOneMechanism Unit Unit Unit Bool Bool Bool where
  action := Kernel.const _ (Measure.dirac b)
  update := Kernel.const _ (Measure.dirac ())
  action_isMarkov := inferInstance
  update_isMarkov := inferInstance

def schedule (c : Bool) : PlayerTwoMechanism Unit Unit Unit Bool Bool Bool where
  action := Kernel.const _ (Measure.dirac c)
  update := Kernel.const _ (Measure.dirac ())
  action_isMarkov := inferInstance
  update_isMarkov := inferInstance

def game (b : Bool) : TwoPlayerGenerator Unit Unit Unit Bool Bool Bool where
  player1 := player b
  player2 := schedule false
  common := Kernel.const _ (Measure.dirac ())
  common_isMarkov := inferInstance

/-- The neutral world just copies the sampled second action. -/
def world : Kernel (WorldInput (GameState Unit Unit Unit) Bool (Bool × Bool)) Bool :=
  Kernel.deterministic (fun i => i.2.2) Measurable.of_discrete

instance world_isMarkov : IsMarkovKernel world := by unfold world; infer_instance

def advancing : I → Bool := fun _ => true
def stalled : I → Bool := fun i => phase i.1.1
def treatedNext : I → Bool := fun i => phase i.1.1 || i.1.2.1
def ownNext : I → Bool := fun i => phase i.1.1 || i.1.2.2
def outcomeNext : I → Bool := fun i => phase i.1.1 || i.2
def oldWorldNext : I → Bool := fun i => phase i.1.1 || i.1.1.2

theorem strict_schedule (t : Bool) : IsStrictlyNonReactive (schedule t) := by
  refine ⟨⟨Kernel.const _ (Measure.dirac t),?_⟩,
    ⟨Kernel.const _ (Measure.dirac ()),?_⟩⟩ <;>
      apply Kernel.ext <;> intro i <;> rfl

theorem game_exogenous (b : Bool) : IsExogenousCommon (game b) := by
  refine ⟨Kernel.const _ (Measure.dirac ()),?_⟩
  apply Kernel.ext
  intro i
  rfl

theorem own_clock_strict : IsStrictlyNonReactive (anchor schedule ownNext) :=
  clock_autonomy_of_key_factor schedule ownNext (fun k => k.1.2.2 || k.2)
    (fun _ => rfl) strict_schedule

theorem own_clock_exogenous : IsExogenousCommon (generator (game false) schedule ownNext) :=
  inherited_exogeneity (game false) schedule ownNext (game_exogenous false)

theorem treated_clock_not_strict : ¬ IsStrictlyNonReactive (anchor schedule treatedNext) :=
  not_strict_of_same_key_clock_ne schedule treatedNext
    (input false false false false false) (input false false true false false) rfl (by decide)

theorem outcome_clock_not_strict : ¬ IsStrictlyNonReactive (anchor schedule outcomeNext) :=
  not_strict_of_same_key_clock_ne schedule outcomeNext
    (input false false false false false) (input false false false false true) rfl (by decide)

theorem treated_key_equal :
    anchorUpdateKey (input false false false false false) =
      anchorUpdateKey (input false false true false false) := rfl

theorem treated_zero_mass :
    (anchor schedule treatedNext).update (input false false false false false)
      (Set.univ ×ˢ {true}) = 0 := by
  rw [update_clock_mass]
  simp [treatedNext,input,state,PrivateClock.phase]

theorem treated_one_mass :
    (anchor schedule treatedNext).update (input false false true false false)
      (Set.univ ×ˢ {true}) = 1 := by
  rw [update_clock_mass]
  simp [treatedNext,input,state,PrivateClock.phase]

/-- The replacement changes only player one. The private clock rule and the
common and physical kernels remain fixed, hence this is a reactive retained
anchor example, not a strict opponent-locked claim. -/
theorem treatment_is_closedLoop :
    (generator (game false) schedule treatedNext).closedLoop
      (PrivateClock.playerOne (T := Bool) (player true)) =
        generator (game true) schedule treatedNext := rfl

theorem treatment_same_world :
    ((generator (game false) schedule treatedNext).toModel (PrivateClock.physical world)).world =
      ((generator (game true) schedule treatedNext).toModel (PrivateClock.physical world)).world := by
  simp only [TwoPlayerGenerator.toModel_world]

/-- Mass of the actually sampled mark: (b,c), realized world c, next phase u.
This is the actual frozen oneStepHistoryKernel, not a separately declared table. -/
def markMass (b : Bool) (next : I → Bool) (c old u : Bool) : ℝ≥0∞ :=
  ((generator (game b) schedule next).toModel (PrivateClock.physical world)).oneStepHistoryKernel
    (state c old) {(((b,c),c),((),((),((),u))))}

theorem actual_mark_mass (b : Bool) (next : I → Bool) (c old u : Bool) :
    markMass b next c old u = if u = next (input c old b c c) then 1 else 0 := by
  classical
  rw [markMass, actual_history_atom, history_atom]
  simp [state,input,game,player,schedule,world,PrivateClock.drop,PrivateClock.phase,
    TwoPlayerGenerator.toModel,TwoPlayerGenerator.toGenerator_action_apply,
    TwoPlayerGenerator.toGenerator_update_apply,TwoPlayerGenerator.openLoop,
    Kernel.const_apply,Kernel.deterministic_apply,Measure.dirac_prod_dirac,Measure.dirac_apply']
  all_goals
    split_ifs <;> simp_all

theorem baseline_mark_stalls : markMass false treatedNext false false false = 1 := by
  simp [actual_mark_mass,treatedNext,input,state,PrivateClock.phase]

theorem treatment_mark_advances : markMass true treatedNext false false true = 1 := by
  simp [actual_mark_mass,treatedNext,input,state,PrivateClock.phase]

theorem treatment_wrong_clock_zero : markMass true treatedNext false false false = 0 := by
  simp [actual_mark_mass,treatedNext,input,state,PrivateClock.phase]

/-- The old world is true, the actual sampled next world is false.
A clock reading x' must not instead read the old x. -/
theorem sampled_outcome_stalls : markMass true outcomeNext false true false = 1 := by
  simp [actual_mark_mass,outcomeNext,input,state,PrivateClock.phase]

theorem wrong_old_world_clock_zero : markMass true outcomeNext false true true = 0 := by
  simp [actual_mark_mass,outcomeNext,input,state,PrivateClock.phase]

theorem old_world_mutant_advances : markMass true oldWorldNext false true true = 1 := by
  simp [actual_mark_mass,oldWorldNext,input,state,PrivateClock.phase]

theorem advancing_first_mark : markMass false advancing false false true = 1 := by
  simp [actual_mark_mass,advancing]

theorem stalled_first_mark : markMass false stalled false false false = 1 := by
  simp [actual_mark_mass,stalled,input,state,PrivateClock.phase]

/-- The actual first marked rows select different phases with probability
one. The nonconstant schedule then distinguishes the second action rows. -/
theorem finite_stalled_not_advancing :
    (anchor schedule advancing).action (state true false) {true} = 1 ∧
      (anchor schedule stalled).action (state false false) {true} = 0 := by
  constructor <;> simp [anchor_action,schedule,state,PrivateClock.phase,
    Kernel.const_apply,Measure.dirac_apply']

end
end PermanssonResearch.MultiAgent.EndogenousClock.Fixture

namespace PermanssonResearch.MultiAgent.EndogenousClock.DeterministicReconciliation

open PermanssonLean
open MeasurableNatPrivateClock
open MeasurableNatPrivateClock.RealFixture
noncomputable section

/-- The general measurable deterministic theory already supports id. This
is a specialization of the original actual projection, not a new lift. -/
theorem stalled_real_projection (t : ℕ)
    (μ : Measure (OldState (S0 := ℝ) (S1 := ℝ) (S2 := ℝ) (X := ℝ))) [IsProbabilityMeasure μ] :
    (((MeasurableNatPrivateClock.generator baseline schedule id).toModel (physical world)).pathLaw
      (μ.map (lift t))).map (fun w n => drop (w n)) =
        Chronological.law (scheduledKernel baseline world schedule id t) μ :=
  MeasurableNatPrivateClock.actual_projection baseline world schedule id t μ

theorem stalled_real_update (t : ℕ)
    (y : OldState (S0 := ℝ) (S1 := ℝ) (S2 := ℝ) (X := ℝ)) :
    (MeasurableNatPrivateClock.anchor schedule id).update
      ((lift t y,(0,0)),0) (Set.univ ×ˢ {t}) = 1 := by
  letI := (schedule t).update_isMarkov
  rw [MeasurableNatPrivateClock.anchor_update,Measure.map_apply (by fun_prop)
    (MeasurableSet.univ.prod (measurableSet_singleton _))]
  simp [phase,lift,liftStrategic,schedule]

/-- For the original nonperiodic schedule the action row at the next
declared phase differs; both runs start at phase zero. -/
theorem stalled_not_advancing
    (y : OldState (S0 := ℝ) (S1 := ℝ) (S2 := ℝ) (X := ℝ)) :
    (MeasurableNatPrivateClock.anchor schedule id).action (lift 0 y) ≠
      (MeasurableNatPrivateClock.anchor schedule Nat.succ).action (lift 1 y) := by
  change (schedule 0).action y ≠ (schedule 1).action y
  exact scheduled_actions_differ 0 1 (by decide) y

/-- With a constant schedule the old-state projected full laws agree,
even though the actual retained clock coordinates differ. -/
theorem constant_schedule_projection_equal (t : ℕ)
    (μ : Measure (OldState (S0 := ℝ) (S1 := ℝ) (S2 := ℝ) (X := ℝ))) [IsProbabilityMeasure μ] :
    (((MeasurableNatPrivateClock.generator baseline (fun _ => schedule 0) id).toModel
      (physical world)).pathLaw (μ.map (lift t))).map (fun w n => drop (w n)) =
    (((MeasurableNatPrivateClock.generator baseline (fun _ => schedule 0) Nat.succ).toModel
      (physical world)).pathLaw (μ.map (lift t))).map (fun w n => drop (w n)) := by
  have h0 := MeasurableNatPrivateClock.actual_projection baseline world (fun _ => schedule 0) id t μ
  have h1 := MeasurableNatPrivateClock.actual_projection baseline world (fun _ => schedule 0) Nat.succ t μ
  exact h0.trans h1.symm

end
end PermanssonResearch.MultiAgent.EndogenousClock.DeterministicReconciliation
