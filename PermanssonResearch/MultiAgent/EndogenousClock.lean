import PermanssonResearch.MultiAgent.PrivateClockTransport

/-! M-03: finite input-dependent private clock.

The clock is declared in the new baseline state. Its next value is a
deterministic function of the actual full update input, after action and world
sampling. This is the finite conditional-product subclass, not a new physical
time parameter. The fixed world and common update are pulled back from the
original model. A reactive retained anchor is not automatically strict.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace PermanssonResearch.MultiAgent.EndogenousClock

open PermanssonLean
open PrivateClock (OldState NewState lift drop phase dropWorld dropInput rows)
set_option autoImplicit false

variable {S0 S1 S2 X A1 A2 T : Type*}
variable [MeasurableSpace S0] [MeasurableSpace S1] [MeasurableSpace S2]
variable [MeasurableSpace X] [MeasurableSpace A1] [MeasurableSpace A2] [MeasurableSpace T]
variable [Fintype S0] [Fintype S1] [Fintype S2] [Fintype X] [Fintype A1] [Fintype A2] [Fintype T]
variable [MeasurableSingletonClass S0] [MeasurableSingletonClass S1]
variable [MeasurableSingletonClass S2] [MeasurableSingletonClass X]
variable [MeasurableSingletonClass A1] [MeasurableSingletonClass A2] [MeasurableSingletonClass T]

abbrev ClockInput (S0 S1 S2 X A1 A2 T : Type*) :=
  UpdateInput (GameState S0 S1 (S2 × T)) X (A1 × A2)

/-- A phase-indexed mechanism with a deterministic clock update on the actual
sampled input. All input functions are measurable in this finite scope. -/
noncomputable def anchor (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T) :
    PlayerTwoMechanism S0 S1 (S2 × T) X A1 A2 where
  action := rows (fun y => (a (phase y)).action (drop y))
  update := rows (fun i => ((a (phase i.1.1)).update (dropInput i)).prod
    (Measure.dirac (next i)))
  action_isMarkov := ⟨fun y => by
    change IsProbabilityMeasure ((a (phase y)).action (drop y))
    letI := (a (phase y)).action_isMarkov
    infer_instance⟩
  update_isMarkov := ⟨fun i => by
    change IsProbabilityMeasure (((a (phase i.1.1)).update (dropInput i)).prod
      (Measure.dirac (next i)))
    letI := (a (phase i.1.1)).update_isMarkov
    infer_instance⟩

noncomputable def generator (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T) :
    TwoPlayerGenerator S0 S1 (S2 × T) X A1 A2 where
  player1 := PrivateClock.playerOne G.player1
  player2 := anchor a next
  common := G.common.comap dropInput (measurable_of_finite _)
  common_isMarkov := by letI := G.common_isMarkov; infer_instance

theorem anchor_action (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (y : NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T)) :
    (anchor a next).action y = (a (phase y)).action (drop y) := rfl

theorem anchor_update (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (i : ClockInput S0 S1 S2 X A1 A2 T) :
    (anchor a next).update i =
      ((a (phase i.1.1)).update (dropInput i)).prod (Measure.dirac (next i)) := rfl

/-- Literal reduction to the already implemented finite deterministic lift. -/
theorem generator_deterministic (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2) (f : T → T) :
    generator G a (fun i => f (phase i.1.1)) = PrivateClock.generator G a f := rfl

theorem inherited_feasibility
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (legal : T → OldState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) → Set A2)
    (h : ∀ t y, (a t).action y (legal t y) = 1)
    (y : NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T)) :
    (anchor a next).action y (legal (phase y) (drop y)) = 1 := h _ _

theorem inherited_exogeneity (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (hG : IsExogenousCommon G) : IsExogenousCommon (generator G a next) := by
  obtain ⟨c,hc⟩ := hG.common_factors
  refine ⟨c,?_⟩
  apply Kernel.ext
  intro i
  change G.common (dropInput i) = c (commonUpdateKey i)
  rw [hc,Kernel.comap_apply]
  rfl

/-- The probability of each declared next clock value is exactly its
deterministic indicator, measured on the genuine private update kernel. -/
theorem update_clock_mass [DecidableEq T]
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (i : ClockInput S0 S1 S2 X A1 A2 T) (u : T) :
    (anchor a next).update i (Set.univ ×ˢ {u}) = if u = next i then 1 else 0 := by
  classical
  letI := (a (phase i.1.1)).update_isMarkov
  rw [anchor_update, Measure.prod_prod, measure_univ, one_mul]
  rw [Measure.dirac_apply' _ (measurableSet_singleton u)]
  simp [Set.indicator_apply, eq_comm]

/-- A replacement of player one's mechanism retains the same clocked anchor
and the same common update. The world is the same pullback in both models. -/
theorem closedLoop_retained_clock (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (r : PlayerOneMechanism S0 S1 (S2 × T) X A1 A2) :
    ((generator G a next).closedLoop r).player2 = (generator G a next).player2 ∧
      ((generator G a next).closedLoop r).common = (generator G a next).common := ⟨rfl,rfl⟩

theorem protocol_world_eq (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (P : Kernel (WorldInput (GameState S0 S1 S2) X (A1 × A2)) X) [IsMarkovKernel P]
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (r : PlayerOneMechanism S0 S1 (S2 × T) X A1 A2)
    (b : PlayerTwoMechanism S0 S1 (S2 × T) X A1 A2) :
    (((generator G a next).openLoop r b).toModel (PrivateClock.physical P)).world =
      ((generator G a next).toModel (PrivateClock.physical P)).world := rfl

end PermanssonResearch.MultiAgent.EndogenousClock
