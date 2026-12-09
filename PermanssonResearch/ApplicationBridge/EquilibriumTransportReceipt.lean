import PermanssonResearch.ApplicationBridge.FiniteWorldInput
import PermanssonResearch.ApplicationBridge.EquilibriumReceipt
import PermanssonResearch.Games.EquilibriumRegimeTransport

/-! Interpretation of literal finite primitive rows in their original strategic,
world and action types. Every primitive discrepancy is checked on its whole domain. -/
namespace PermanssonResearch.ApplicationBridge.EquilibriumTransportReceipt

open MeasureTheory ProbabilityTheory PermanssonLean PermanssonResearch
open ApproxEquilibrium Perturbation
open scoped BigOperators
set_option autoImplicit false

variable {ns nx na : ℕ}

noncomputable def literalKernel {D : Type*} [MeasurableSpace D] [DiscreteMeasurableSpace D]
    {n : ℕ} (p : D → Fin n → ℚ) (hp : ∀ i, Simplex (p i)) : Kernel D (Fin n) where
  toFun i := (realRow (p i) (hp i)).measure
  measurable' := Measurable.of_discrete

instance {D : Type*} [MeasurableSpace D] [DiscreteMeasurableSpace D]
    {n : ℕ} (p : D → Fin n → ℚ) (hp : ∀ i, Simplex (p i)) :
    IsMarkovKernel (literalKernel p hp) :=
  ⟨fun i => ActionTrace.Row.measure_probability (realRow (p i) (hp i))⟩

abbrev World := FiniteWorldInput ns nx na
abbrev State (ns nx : ℕ) := Fin ns × Fin nx

def rowDistance {n : ℕ} (p q : Fin n → ℚ) : ℚ := (∑ i, |p i - q i|) / 2

theorem literal_tv {D : Type*} [MeasurableSpace D] [DiscreteMeasurableSpace D]
    {n : ℕ} (p q : D → Fin n → ℚ) (hp : ∀ i, Simplex (p i)) (hq : ∀ i, Simplex (q i))
    (i : D) : ProbabilitySupport.eventTotalVariation
      (literalKernel p hp i) (literalKernel q hq i) = (rowDistance (p i) (q i) : ℝ) := by
  change ProbabilitySupport.eventTotalVariation (realRow _ _).measure (realRow _ _).measure = _
  rw [eventTV_eq_rowTV, rowTV_half_l1]
  simp [rowDistance, realRow, PrivateStageReceipt.ratRow]

def actionRows (w : World (ns := ns) (nx := nx) (na := na)) (y : State ns nx) := w.alpha y.1 y.2
def worldRows (w : World (ns := ns) (nx := nx) (na := na))
    (i : WorldInput (Fin ns) (Fin nx) (Fin na)) := w.world i.1.1 i.1.2 i.2
def updateRows (w : World (ns := ns) (nx := nx) (na := na))
    (i : UpdateInput (Fin ns) (Fin nx) (Fin na)) := w.update i.1.1.1 i.1.1.2 i.1.2 i.2

theorem actionSimplex (w : FiniteWorldInput ns nx na) (i : State ns nx) :
    Simplex (actionRows w i) := ⟨w.alpha_nonneg i.1 i.2, w.alpha_sum_one ..⟩
theorem worldSimplex (w : FiniteWorldInput ns nx na) (i : WorldInput (Fin ns) (Fin nx) (Fin na)) :
    Simplex (worldRows w i) := ⟨w.world_nonneg i.1.1 i.1.2 i.2, w.world_sum_one ..⟩
theorem updateSimplex (w : FiniteWorldInput ns nx na) (i : UpdateInput (Fin ns) (Fin nx) (Fin na)) :
    Simplex (updateRows w i) := ⟨w.update_nonneg i.1.1.1 i.1.1.2 i.1.2 i.2, w.update_sum_one ..⟩

noncomputable def model (w : FiniteWorldInput ns nx na) :
    StrategicWorldModel (Fin ns) (Fin nx) (Fin na) where
  generator := {
    action := literalKernel (actionRows w) (actionSimplex w)
    update := literalKernel (updateRows w) (updateSimplex w)
    action_isMarkov := ⟨fun i => (realRow _ (actionSimplex w i)).measure_probability⟩
    update_isMarkov := ⟨fun i => (realRow _ (updateSimplex w i)).measure_probability⟩ }
  world := literalKernel (worldRows w) (worldSimplex w)
  world_isMarkov := ⟨fun i => (realRow _ (worldSimplex w i)).measure_probability⟩

structure Errors where
  action : ℚ
  physical : ℚ
  update : ℚ
  deriving DecidableEq

def Within (w v : FiniteWorldInput ns nx na) (e : Errors) : Prop :=
  (0 ≤ e.action ∧ e.action ≤ 1) ∧ (0 ≤ e.physical ∧ e.physical ≤ 1) ∧
  (0 ≤ e.update ∧ e.update ≤ 1) ∧
  (∀ i, rowDistance (actionRows w i) (actionRows v i) ≤ e.action) ∧
  (∀ i, rowDistance (worldRows w i) (worldRows v i) ≤ e.physical) ∧
  (∀ i, rowDistance (updateRows w i) (updateRows v i) ≤ e.update)

instance (w v : FiniteWorldInput ns nx na) (e : Errors) : Decidable (Within w v e) := by
  unfold Within
  infer_instance

noncomputable def bounds (w v : FiniteWorldInput ns nx na) (e : Errors) (h : Within w v e) :
    PrimitiveErrorBounds (model w) (model v) where
  actionError := e.action
  worldError := e.physical
  updateError := e.update
  action_nonneg := by exact_mod_cast h.1.1
  action_le_one := by exact_mod_cast h.1.2
  world_nonneg := by exact_mod_cast h.2.1.1
  world_le_one := by exact_mod_cast h.2.1.2
  update_nonneg := by exact_mod_cast h.2.2.1.1
  update_le_one := by exact_mod_cast h.2.2.1.2
  action_tv i := by
    change ProbabilitySupport.eventTotalVariation (literalKernel _ _ i) (literalKernel _ _ i) ≤ _
    rw [literal_tv (actionRows w) (actionRows v) (actionSimplex w) (actionSimplex v) i]
    exact_mod_cast h.2.2.2.1 i
  world_tv i := by
    change ProbabilitySupport.eventTotalVariation (literalKernel _ _ i) (literalKernel _ _ i) ≤ _
    rw [literal_tv (worldRows w) (worldRows v) (worldSimplex w) (worldSimplex v) i]
    exact_mod_cast h.2.2.2.2.1 i
  update_tv i := by
    change ProbabilitySupport.eventTotalVariation (literalKernel _ _ i) (literalKernel _ _ i) ≤ _
    rw [literal_tv (updateRows w) (updateRows v) (updateSimplex w) (updateSimplex v) i]
    exact_mod_cast h.2.2.2.2.2 i

end PermanssonResearch.ApplicationBridge.EquilibriumTransportReceipt
