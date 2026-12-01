import PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel
import PermanssonResearch.MultiAgent.EndogenousClockTransport

/-! M-05 / historical M-02: actual sampled histories for one fixed reactive
Boolean mechanism. Both protocols use the same opponent and physical kernel.
The strict autonomous marked theorem is not invoked. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace PermanssonResearch.MultiAgent.ReactiveMarkedHistory
open PermanssonLean PermanssonResearch.MultiAgent
open MarkedStrategicPathCountermodel
open PermanssonResearch.X1 (coin coin_probability coin_true coin_false)
set_option autoImplicit false
noncomputable section

abbrev S := GameState Unit Unit Bool
abbrev H := ((Bool × Bool) × Unit) × S
abbrev Mark := Bool × (Unit × Bool)

def state (k : Bool) : Y := (((),((),k)),())
def history (a b k : Bool) : H := (((a,b),()),((),((),k)))
def realized (a b : Bool) : H := history a b (markedNextKey a b)
def mark (b k : Bool) : Mark := (b,((),k))
def markFn (a b : Bool) : Mark := mark b (markedNextKey a b)
def markKey (m : Mark) : Bool := m.2.2
def stateKey (y : Y) : Bool := y.1.2.2
def nextState (h : H) : Y := (h.2,h.1.2)

def protocol (a : Bool) : TwoPlayerGenerator Unit Unit Bool Unit Bool Bool :=
  game.closedLoop (player a)

def model (a : Bool) : StrategicWorldModel S Unit (Bool × Bool) :=
  (protocol a).toModel world

theorem same_opponent_mechanism (a : Bool) : (protocol a).player2 = opponent := by
  change (game.closedLoop (player a)).player2 = opponent
  rw [TwoPlayerGenerator.closedLoop_player2] <;> rfl

theorem same_common_mechanism (a : Bool) : (protocol a).common = game.common :=
  TwoPlayerGenerator.closedLoop_common game (player a)

theorem same_physical_kernel (a : Bool) : (model a).world = world :=
  TwoPlayerGenerator.toModel_world (protocol a) world

theorem reactive_not_strict : ¬ IsStrictlyNonReactive opponent :=
  original_strict_anchor_premise_rejected

def fair : Measure Bool := coin (1/2)

instance fair_isProbability : IsProbabilityMeasure fair :=
  coin_probability _ (by norm_num)

theorem fair_atom (b : Bool) : fair {b} = ENNReal.ofReal (1/2 : ℝ) := by
  cases b with
  | false => rw [fair,coin_false]; norm_num
  | true => simpa [fair] using coin_true (1/2)

def historyRow (a : Bool) : Measure H := fair.map (realized a)
def markRow (a : Bool) : Measure Mark := fair.map (markFn a)

instance historyRow_isProbability (a : Bool) : IsProbabilityMeasure (historyRow a) := by
  unfold historyRow
  infer_instance

instance markRow_isProbability (a : Bool) : IsProbabilityMeasure (markRow a) := by
  unfold markRow
  infer_instance

/-- All three stages of the frozen actual source contribute to the atom.
The opponent update consumes the sampled joint action, not an independent bit. -/
theorem reactive_history_row_atom (a old c b k : Bool) :
    (model a).oneStepHistoryKernel (state old) {history c b k} =
      if c = a ∧ k = markedNextKey a b then fair {b} else 0 := by
  classical
  rw [show history c b k = (((c,b),()),((),((),k))) by rfl,
    EndogenousClock.history_atom]
  change ((protocol a).toGenerator.action (state old) {(c,b)}) *
    world (state old,(c,b)) {()} *
      ((protocol a).toGenerator.update (sourceInput c b old) {((),((),k))}) = _
  rw [Autonomous.action_atom,Autonomous.update_atom]
  change ((player a).action (state old) {c} * opponent.action (state old) {b}) *
    world (state old,(c,b)) {()} *
      (game.common (sourceInput c b old) {()} *
        ((player a).update (sourceInput c b old) {()} *
          opponent.update (sourceInput c b old) {k})) = _
  rw [actual_opponent_private_update]
  cases a <;> cases c <;> cases b <;> cases k <;>
    simp [player,opponent,game,world,fair,markedNextKey,
      Kernel.deterministic_apply,Kernel.const_apply,Measure.dirac_apply']

theorem reference_history_row_atom (a c b k : Bool) :
    historyRow a {history c b k} =
      if c = a ∧ k = markedNextKey a b then fair {b} else 0 := by
  classical
  rw [historyRow,Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have he : realized a ⁻¹' ({history c b k} : Set H) =
      if c = a ∧ k = markedNextKey a b then {b} else ∅ := by
    ext d
    cases a <;> cases c <;> cases b <;> cases k <;> cases d <;>
      simp [realized,history,markedNextKey]
  rw [he]
  split_ifs <;> simp

/-- Equality of the entire actual sampled history row at EVERY old state. -/
theorem reactive_history_row_actual (a : Bool) (y : Y) :
    (model a).oneStepHistoryKernel y = historyRow a := by
  rcases y with ⟨⟨s0,s1,old⟩,x⟩
  cases s0
  cases s1
  cases x
  apply Measure.ext_of_singleton
  rintro ⟨⟨⟨c,b⟩,u⟩,v0,v1,k⟩
  cases u
  cases v0
  cases v1
  exact (reactive_history_row_atom a old c b k).trans
    (reference_history_row_atom a c b k).symm

theorem historyRow_mark (a : Bool) :
    (historyRow a).map (_root_.PermanssonResearch.MultiAgent.Autonomous.opponentMark : H → Mark) = markRow a := by
  rw [historyRow,markRow,Measure.map_map (measurable_of_finite _) (measurable_of_finite _)] <;> rfl

theorem reactive_marked_row_actual (a : Bool) (y : Y) :
    ((model a).oneStepHistoryKernel y).map (_root_.PermanssonResearch.MultiAgent.Autonomous.opponentMark : H → Mark) = markRow a := by
  rw [reactive_history_row_actual]
  exact historyRow_mark a

theorem markRow_atom (a b k : Bool) :
    markRow a {mark b k} = if k = markedNextKey a b then fair {b} else 0 := by
  classical
  rw [markRow,Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have he : markFn a ⁻¹' ({mark b k} : Set Mark) =
      if k = markedNextKey a b then {b} else ∅ := by
    ext c
    cases a <;> cases b <;> cases k <;> cases c <;>
      simp [markFn,mark,markedNextKey]
  rw [he]
  split_ifs <;> simp

theorem reactive_marked_row_atom (a : Bool) (y : Y) (b k : Bool) :
    (((model a).oneStepHistoryKernel y).map (_root_.PermanssonResearch.MultiAgent.Autonomous.opponentMark : H → Mark)) {mark b k} =
      ENNReal.ofReal ((actualMarkedAtom a b k : ℚ) : ℝ) := by
  rw [reactive_marked_row_actual,markRow_atom,fair_atom]
  cases a <;> cases b <;> cases k <;> norm_num [actualMarkedAtom,markedNextKey]

/-- Erasing the action is a marginalization, not independence of the mark. -/
theorem markRow_key (a : Bool) : (markRow a).map markKey = fair := by
  classical
  rw [markRow,Measure.map_map (measurable_of_finite markKey) (measurable_of_finite (markFn a))]
  change fair.map (markedNextKey a) = fair
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have he : markedNextKey a ⁻¹' ({k} : Set Bool) = {markedNextKey a k} := by
    ext b
    cases a <;> cases b <;> cases k <;> simp [markedNextKey]
  rw [he,fair_atom,fair_atom]

end
end PermanssonResearch.MultiAgent.ReactiveMarkedHistory
