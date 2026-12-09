import PermanssonResearch.HistorySemantics.Signature

/-! Finite stationary refinement retains every marked, labelled transition. -/
namespace PermanssonResearch.HistorySemantics

open ActionTrace
open scoped Classical

variable {S J M Q : Type*} [Fintype S] [Fintype M]
variable (p : Protocol S J M Q)

/-- Tests can inspect the next mark and any function of the next class. -/
def Descends (r : Setoid S) (f : M × S → ℝ) : Prop :=
  ∀ m x y, r.r x y → f (m, x) = f (m, y)

def refinesStep (r : Setoid S) : Setoid S where
  r x y := r.r x y ∧ ∀ j (f : M × S → ℝ), Descends r f →
    (p.row j x).expect f = (p.row j y).expect f
  iseqv := {
    refl := fun x => ⟨r.refl' x, fun _ _ _ => rfl⟩
    symm := fun h => ⟨r.symm' h.1, fun j f hf => (h.2 j f hf).symm⟩
    trans := fun h k => ⟨r.trans' h.1 k.1, fun j f hf => (h.2 j f hf).trans (k.2 j f hf)⟩ }

def partition : ℕ → Setoid S
  | 0 => Setoid.ker p.readout
  | n+1 => refinesStep p (partition n)

theorem refinesStep_le (r : Setoid S) : refinesStep p r ≤ r := fun _ _ h => h.1

theorem refinesStep_mono {r t : Setoid S} (h : r ≤ t) :
    refinesStep p r ≤ refinesStep p t := by
  intro x y heq
  exact ⟨h heq.1, fun j f hf => heq.2 j f (fun m a b hab => hf m a b (h hab))⟩

/-- All stable competitors respecting the readout refine every round. -/
theorem stable_le_partition (r : Setoid S) (hread : r ≤ Setoid.ker p.readout)
    (hstable : r ≤ refinesStep p r) (n : ℕ) : r ≤ partition p n := by
  induction n with
  | zero => exact hread
  | succ n ih => exact le_trans hstable (refinesStep_mono p ih)

private noncomputable def pairs (r : Setoid S) : Finset (S × S) := by
  classical exact Finset.univ.filter fun xy => r.r xy.1 xy.2

private theorem mem_pairs {r : Setoid S} {x y : S} : (x,y) ∈ pairs r ↔ r.r x y := by
  classical simp [pairs]

/-- Every strict refinement deletes a related pair. At the smallest attained
pair count inclusion is equality, hence the finite refinement terminates. -/
theorem exists_stable_round : ∃ n, partition p (n+1) = partition p n := by
  classical
  let size := fun n => (pairs (partition p n)).card
  have hex : ∃ k, ∃ n, size n = k := ⟨_, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hex
  have hmin := Nat.find_min' hex (show ∃ i, size i = size (n+1) from ⟨_, rfl⟩)
  have incl : pairs (partition p (n+1)) ⊆ pairs (partition p n) := by
    rintro ⟨x,y⟩ h
    exact mem_pairs.mpr ((mem_pairs.mp h).1)
  have heq : pairs (partition p (n+1)) = pairs (partition p n) :=
    Finset.eq_of_subset_of_card_le incl (by simpa only [← hn] using hmin)
  refine ⟨n, Setoid.ext fun x y => ?_⟩
  exact (mem_pairs (r := partition p (n+1))).symm.trans (by rw [heq]; exact mem_pairs)

noncomputable def stablePartition : Setoid S := partition p (Nat.find (exists_stable_round p))

theorem stablePartition_fixed : refinesStep p (stablePartition p) = stablePartition p :=
  Nat.find_spec (exists_stable_round p)

theorem stablePartition_readout : stablePartition p ≤ Setoid.ker p.readout := by
  suffices ∀ n, partition p n ≤ Setoid.ker p.readout from this _
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (refinesStep_le p _) ih

theorem stablePartition_coarsest (r : Setoid S) (hread : r ≤ Setoid.ker p.readout)
    (hstable : r ≤ refinesStep p r) : r ≤ stablePartition p :=
  stable_le_partition p r hread hstable _

/-- The factor maps the competitor's classes onto the coarsest classes. -/
def quotientFactor (r t : Setoid S) (h : r ≤ t) : Quotient r → Quotient t :=
  Quotient.map id (fun _ _ hxy => h hxy)

omit [Fintype S] in
theorem quotientFactor_surjective (r t : Setoid S) (h : r ≤ t) :
    Function.Surjective (quotientFactor r t h) := by
  intro y
  obtain ⟨s,rfl⟩ := Quotient.exists_rep y
  exact ⟨Quotient.mk r s, rfl⟩

/-- Two maximal stable representations have canonically equivalent class types. -/
def quotientEquiv (r t : Setoid S) (h : r ≤ t) (k : t ≤ r) : Quotient r ≃ Quotient t where
  toFun := quotientFactor r t h
  invFun := quotientFactor t r k
  left_inv := by rintro ⟨x⟩; rfl
  right_inv := by rintro ⟨x⟩; rfl

/-- Every surjective deterministic stable encoding factors through the quotient
map in the predictive direction: its value determines the stable class. -/
theorem deterministic_factor {V : Type*} (q : S → V) (onto : Function.Surjective q)
    (hread : Setoid.ker q ≤ Setoid.ker p.readout)
    (hstable : Setoid.ker q ≤ refinesStep p (Setoid.ker q)) :
    ∃ f : V → Quotient (stablePartition p), Function.Surjective f ∧
      ∀ s, f (q s) = Quotient.mk _ s := by
  classical
  let f := fun v => Quotient.mk (stablePartition p) (Function.surjInv onto v)
  have heq (s : S) : f (q s) = Quotient.mk _ s := Quotient.sound
    (stablePartition_coarsest p _ hread hstable (Function.rightInverse_surjInv onto (q s)))
  refine ⟨f, ?_, heq⟩
  rintro ⟨s⟩
  exact ⟨q s, heq s⟩

end PermanssonResearch.HistorySemantics
