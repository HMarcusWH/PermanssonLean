import PermanssonResearch.HistorySemantics.FiniteRefinement

/-! Backward finite-horizon refinement on a time-expanded representation.
The Markov-sufficient state alphabet is shared across layers. Each stage can
have its own readout and marked rows. -/

namespace PermanssonResearch.HistorySemantics

variable {S J M Q : Type*} [Fintype S] [Fintype M]

/-- At a given stage, retain the current readout and all labelled transitions
into the already-constructed partition of the next stage. -/
def previousLayer (p : Protocol S J M Q) (next : Setoid S) : Setoid S where
  r x y := p.readout x = p.readout y ∧ ∀ j (f : M × S → ℝ), Descends next f →
    (p.row j x).expect f = (p.row j y).expect f
  iseqv := {
    refl := fun _ => ⟨rfl, fun _ _ _ => rfl⟩
    symm := fun h => ⟨h.1.symm, fun j f hf => (h.2 j f hf).symm⟩
    trans := fun h k => ⟨h.1.trans k.1, fun j f hf => (h.2 j f hf).trans (k.2 j f hf)⟩ }

def backward (terminal : S → Q) : List (Protocol S J M Q) → Setoid S
  | [] => Setoid.ker terminal
  | p :: stages => previousLayer p (backward terminal stages)

/-- Competing layer partitions are admissible precisely if the terminal
readout factors and every layer descends to its stated successor partition. -/
inductive LayerCompetitor (terminal : S → Q) : List (Protocol S J M Q) → Setoid S → Prop
  | last (r : Setoid S) (h : r ≤ Setoid.ker terminal) : LayerCompetitor terminal [] r
  | step {rest : List (Protocol S J M Q)} {t : Setoid S} (p : Protocol S J M Q) (r : Setoid S)
      (next : LayerCompetitor terminal rest t) (h : r ≤ previousLayer p t) :
      LayerCompetitor terminal (p :: rest) r

theorem backward_coarsest {terminal : S → Q} {stages : List (Protocol S J M Q)} {r : Setoid S}
    (comp : LayerCompetitor terminal stages r) : r ≤ backward terminal stages := by
  induction comp with
  | last _ h => exact h
  | step p r _ h ih =>
    intro x y heq
    have old := h heq
    exact ⟨old.1, fun j f hf => old.2 j f (fun m a b hab => hf m a b (ih hab))⟩

end PermanssonResearch.HistorySemantics
