import PermanssonResearch.Composition.SemanticCompatibility
import PermanssonResearch.Composition.ContractRefinement
import Mathlib.Tactic

/-! Finite topological composition. Each edge carries a typed premise
bridge. Local soundness remains an actual proof obligation. -/
namespace PermanssonResearch.Composition
set_option autoImplicit false
universe u

structure Pipeline (S : Type u) (n : ℕ) where
  conclusions : Fin n → Judgement S
  parents : Fin n → Finset (Fin n)
  earlier : ∀ i j, j ∈ parents i → j.val < i.val
  required : Fin n → Fin n → Judgement S
  bridges : ∀ i j, j ∈ parents i → SemanticTransport (conclusions j) (required i j)
  external : Fin n → Prop
  receiptValid : Fin n → Prop
  localSound : ∀ i, external i → receiptValid i →
    (∀ j, j ∈ parents i → (required i j).Holds) → (conclusions i).Holds

theorem pipeline_no_self_dependency {S : Type u} {n : ℕ}
    (p : Pipeline S n) (i : Fin n) : i ∉ p.parents i := by
  intro hi
  exact (lt_irrefl i.val) (p.earlier i i hi)

theorem pipeline_no_two_cycle {S : Type u} {n : ℕ}
    (p : Pipeline S n) (i j : Fin n) :
    ¬ (i ∈ p.parents j ∧ j ∈ p.parents i) := by
  rintro ⟨hi,hj⟩
  have h1 := p.earlier j i hi
  have h2 := p.earlier i j hj
  omega

theorem pipeline_sound {S : Type u} {n : ℕ}
    (p : Pipeline S n) (he : ∀ i, p.external i)
    (hr : ∀ i, p.receiptValid i) : ∀ i, (p.conclusions i).Holds := by
  have aux : ∀ k : ℕ, ∀ i : Fin n, i.val < k → (p.conclusions i).Holds := by
    intro k
    induction k with
    | zero =>
      intro i hi
      omega
    | succ k ih =>
      intro i hi
      apply p.localSound i (he i) (hr i)
      intro j hj
      apply (p.bridges i j hj).implication
      apply ih j
      have h := p.earlier i j hj
      omega
  intro i
  exact aux (i.val+1) i (Nat.lt_succ_self _)

end PermanssonResearch.Composition
