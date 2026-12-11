import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Analysis.Normed.Group.Real

/-!
# Measurable countable admissible menus

The state space is arbitrary measurable and the action indices are natural numbers.
Admissibility is pointwise and has measurable sections.  The least witness constructs
a measurable selector; no measurable maximizer is inferred from pointwise existence.
The value is a bounded supremum.  Only positive-epsilon selection is asserted.
-/

namespace PermanssonResearch.PartialObservation.AdvancedControl

open Set MeasureTheory
noncomputable section

variable {B : Type*} [MeasurableSpace B]

structure CountableMenu (B : Type*) [MeasurableSpace B] where
  feasible : B → ℕ → Prop
  sections : ∀ a, MeasurableSet {b | feasible b a}
  nonempty : ∀ b, ∃ a, feasible b a

namespace CountableMenu

def seed (m : CountableMenu B) (b : B) : ℕ := by
  classical
  exact Nat.find (m.nonempty b)

theorem seed_feasible (m : CountableMenu B) (b : B) : m.feasible b (m.seed b) := by
  classical
  exact Nat.find_spec (m.nonempty b)

theorem measurable_seed (m : CountableMenu B) : Measurable m.seed := by
  classical
  exact measurable_find m.nonempty m.sections

/-- Replace each unavailable index by an explicitly constructed available action. -/
def score (m : CountableMenu B) (q : ℕ → B → ℝ) (a : ℕ) (b : B) : ℝ := by
  classical
  exact if m.feasible b a then q a b else q (m.seed b) b

theorem measurable_score (m : CountableMenu B) (q : ℕ → B → ℝ)
    (hq : ∀ a, Measurable (q a)) (a : ℕ) : Measurable (m.score q a) := by
  classical
  have hm : Measurable (fun p : B × ℕ => q p.2 p.1) :=
    measurable_from_prod_countable_left hq
  exact Measurable.ite (m.sections a) (hq a)
    (hm.comp (measurable_id.prodMk m.measurable_seed))

def supremum (m : CountableMenu B) (q : ℕ → B → ℝ) (b : B) : ℝ :=
  ⨆ a, m.score q a b

theorem measurable_supremum (m : CountableMenu B) (q : ℕ → B → ℝ)
    (hq : ∀ a, Measurable (q a)) : Measurable (m.supremum q) :=
  Measurable.iSup fun a => m.measurable_score q hq a

theorem score_bounded (m : CountableMenu B) (q : ℕ → B → ℝ) (D : ℝ)
    (hb : ∀ a b, ‖q a b‖ ≤ D) (a : ℕ) (b : B) : ‖m.score q a b‖ ≤ D := by
  classical
  unfold score
  split <;> exact hb _ _

theorem supremum_bounded (m : CountableMenu B) (q : ℕ → B → ℝ) (D : ℝ)
    (hb : ∀ a b, ‖q a b‖ ≤ D) (b : B) : ‖m.supremum q b‖ ≤ D := by
  have hs : ∀ a, |m.score q a b| ≤ D := fun a => by
    simpa [Real.norm_eq_abs] using m.score_bounded q D hb a b
  have hbounded : BddAbove (range (fun a => m.score q a b)) :=
    ⟨D, by rintro x ⟨a, rfl⟩; exact (abs_le.mp (hs a)).2⟩
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact (abs_le.mp (hs 0)).1.trans (le_ciSup hbounded 0)
  · exact ciSup_le fun a => (abs_le.mp (hs a)).2

theorem action_le_supremum (m : CountableMenu B) (q : ℕ → B → ℝ) (D : ℝ)
    (hb : ∀ a b, ‖q a b‖ ≤ D) (b : B) (a : ℕ) (ha : m.feasible b a) :
    q a b ≤ m.supremum q b := by
  classical
  have hbounded : BddAbove (range (fun a => m.score q a b)) :=
    ⟨D, by
      rintro x ⟨a, rfl⟩
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using m.score_bounded q D hb a b)⟩
  simpa [supremum, score, ha] using le_ciSup hbounded a

theorem exists_near (m : CountableMenu B) (q : ℕ → B → ℝ) (ε : ℝ)
    (hε : 0 < ε) (b : B) :
    ∃ a, m.feasible b a ∧ m.supremum q b - ε < q a b := by
  classical
  obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup
    (f := fun a => m.score q a b) (sub_lt_self (m.supremum q b) hε)
  by_cases hf : m.feasible b a
  · exact ⟨a, hf, by simpa [score, hf] using ha⟩
  · exact ⟨m.seed b, m.seed_feasible b, by simpa [score, hf] using ha⟩

def choose (m : CountableMenu B) (q : ℕ → B → ℝ) (ε : ℝ) (hε : 0 < ε) (b : B) : ℕ := by
  classical
  exact Nat.find (m.exists_near q ε hε b)

theorem choose_spec (m : CountableMenu B) (q : ℕ → B → ℝ) (ε : ℝ)
    (hε : 0 < ε) (b : B) :
    m.feasible b (m.choose q ε hε b) ∧
      m.supremum q b - ε < q (m.choose q ε hε b) b := by
  classical
  exact Nat.find_spec (m.exists_near q ε hε b)

theorem measurable_choose (m : CountableMenu B) (q : ℕ → B → ℝ)
    (hq : ∀ a, Measurable (q a)) (ε : ℝ) (hε : 0 < ε) :
    Measurable (m.choose q ε hε) := by
  classical
  apply measurable_find (m.exists_near q ε hε)
  intro a
  exact (m.sections a).inter
    (measurableSet_lt ((m.measurable_supremum q hq).sub measurable_const) (hq a))

end CountableMenu
end
end PermanssonResearch.PartialObservation.AdvancedControl
