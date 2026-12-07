import PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
import Mathlib.Tactic

/-! R5c-01: finite complete-continuation feasibility for the actual
observe-first application chronology. The existing R5b value is unchanged.
In particular, an empty menu is not a feasible zero-valued continuation.
The option-valued filtered recurrence is groundwork for the separate
value/receipt correspondence milestone; no unchecked optimum is asserted. -/
namespace PermanssonResearch.Composition
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false

variable {ns nx na no : ℕ}
variable (m : RationalObservationInput ns nx na no)
  (options : Fin (ns * nx) → Finset (Fin na))

/-- A legal action is viable only when every successor observation can
complete the remaining horizon. A zero forward vector has vacuous support. -/
def continuationFeasible : ℕ → (Joint ns nx → ℚ) → Bool
  | 0, _ => true
  | h+1, g => decide (∃ a : Fin na, Legal options g a ∧
      ∀ o : Fin no, continuationFeasible h (observe m (advance m g a) o) = true)

theorem continuationFeasible_succ_iff (h : ℕ) (g : Joint ns nx → ℚ) :
    continuationFeasible m options (h+1) g = true ↔
      ∃ a : Fin na, Legal options g a ∧
        ∀ o : Fin no, continuationFeasible m options h (observe m (advance m g a) o) = true := by
  simp only [continuationFeasible, decide_eq_true_eq]

def viableActions (h : ℕ) (g : Joint ns nx → ℚ) : Finset (Fin na) :=
  Finset.univ.filter (fun a => Legal options g a ∧
    ∀ o : Fin no, continuationFeasible m options h (observe m (advance m g a) o) = true)

theorem viableActions_iff (h : ℕ) (g : Joint ns nx → ℚ) (a : Fin na) :
    a ∈ viableActions m options h g ↔ Legal options g a ∧
      ∀ o : Fin no, continuationFeasible m options h (observe m (advance m g a) o) = true := by
  simp only [viableActions, Finset.mem_filter, Finset.mem_univ, true_and]

theorem continuationFeasible_iff_nonempty (h : ℕ) (g : Joint ns nx → ℚ) :
    continuationFeasible m options (h+1) g = true ↔
      (viableActions m options h g).Nonempty := by
  rw [continuationFeasible_succ_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (viableActions_iff m options h g a).mpr ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (viableActions_iff m options h g a).mp ha⟩

theorem viable_source_feasible (hexact : AdmittedExactly m.worldInput options)
    (h : ℕ) (g : Joint ns nx → ℚ) (a : Fin na)
    (ha : a ∈ viableActions m options h g) (y : Joint ns nx) (hy : g y ≠ 0) :
    m.worldInput.feasible y.1 y.2 a := by
  have hm := (viableActions_iff m options h g a).mp ha
  have hs := (hexact (jointIndex y) a).mp (hm.1 y hy)
  simpa only [Equiv.symm_apply_apply] using hs

theorem viableActions_eq_legalSet (h : ℕ) (g : Joint ns nx → ℚ)
    (hall : ∀ a : Fin na, Legal options g a →
      ∀ o : Fin no, continuationFeasible m options h (observe m (advance m g a) o) = true) :
    viableActions m options h g = legalSet options g := by
  ext a
  rw [viableActions_iff]
  simp only [legalSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.left, fun ha => ⟨ha, hall a ha⟩⟩

/-- The finite decision procedure is equivalent to existence of a COMPLETE
legal deterministic observation tree, not mere local legality. -/
theorem continuationFeasible_iff_tree (h : ℕ) :
    ∀ g : Joint ns nx → ℚ, continuationFeasible m options h g = true ↔
      ∃ p : Belief.Tree (Fin na) (Fin no) h, treeLegal m options h g p = true := by
  induction h with
  | zero =>
    intro g
    constructor
    · intro _
      exact ⟨PUnit.unit, rfl⟩
    · intro _
      rfl
  | succ h ih =>
    intro g
    rw [continuationFeasible_succ_iff]
    constructor
    · rintro ⟨a, ha, hs⟩
      classical
      have ht : ∀ o : Fin no, ∃ p : Belief.Tree (Fin na) (Fin no) h,
          treeLegal m options h (observe m (advance m g a) o) p = true :=
        fun o => (ih _).mp (hs o)
      choose roots hroots using ht
      refine ⟨(a, roots), ?_⟩
      simp only [treeLegal, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ha, hroots⟩
    · rintro ⟨p, hp⟩
      simp only [treeLegal, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact ⟨p.1, hp.1, fun o => (ih _).mpr ⟨p.2 o, hp.2 o⟩⟩

private theorem nonzero_action (d : Belief.Distribution (Fin na)) :
    ∃ a : Fin na, d.weight a ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  have hs := d.sum_one
  simp [hn] at hs

theorem continuationFeasible_of_behavioral (h : ℕ) :
    ∀ (g : Joint ns nx → ℚ) (π : Belief.Behavioral (Fin na) (Fin no) h),
      LegalB m options h g π → continuationFeasible m options h g = true := by
  induction h with
  | zero => intro _ _ _; rfl
  | succ h ih =>
    intro g π hp
    obtain ⟨a, ha⟩ := nonzero_action π.1
    obtain ⟨hl, hn⟩ := hp a ha
    exact (continuationFeasible_succ_iff m options h g).mpr
      ⟨a, hl, fun o => ih _ (π.2 a o) (hn o)⟩

theorem continuationFeasible_iff_behavioral (h : ℕ) (g : Joint ns nx → ℚ) :
    continuationFeasible m options h g = true ↔
      ∃ π : Belief.Behavioral (Fin na) (Fin no) h, LegalB m options h g π := by
  constructor
  · intro hf
    obtain ⟨p, hp⟩ := (continuationFeasible_iff_tree m options h g).mp hf
    exact ⟨Belief.Tree.behavioral h p, tree_legal m options h g p hp⟩
  · rintro ⟨π, hp⟩
    exact continuationFeasible_of_behavioral m options h g π hp

theorem continuationFeasible_zero [NeZero na] (h : ℕ) :
    continuationFeasible m options h (fun _ => 0) = true := by
  induction h with
  | zero => rfl
  | succ h ih =>
    apply (continuationFeasible_succ_iff m options h _).mpr
    refine ⟨0, ?_, ?_⟩
    · intro y hy
      exact False.elim (hy rfl)
    · intro o
      have hz : observe m (advance m (fun _ => 0) (0 : Fin na)) o =
          (fun _ => 0) := by
        funext y
        simp [observe, advance]
      rw [hz]
      exact ih

/-- An impossible observation need not admit a normalized posterior, and
its zero forward vector imposes no extra policy feasibility requirement. -/
theorem continuationFeasible_zero_mass [NeZero na]
    (h : ℕ) (g : Joint ns nx → ℚ) (hg : ∀ y, 0 ≤ g y)
    (o : Fin no) (hz : (∑ y, observe m g o y) = 0) :
    continuationFeasible m options h (observe m g o) = true := by
  have hf : observe m g o = (fun _ => 0) := by
    funext y
    have hle : observe m g o y ≤ ∑ z, observe m g o z :=
      Finset.single_le_sum (fun z _ => observe_nonneg m g hg o z) (Finset.mem_univ y)
    exact le_antisymm (hz ▸ hle) (observe_nonneg m g hg o y)
  rw [hf]
  exact continuationFeasible_zero m options h

/-- Observe the initial law before any physical action. -/
def rootFeasible (prior : RationalBelief ns nx) (h : ℕ) : Bool :=
  decide (∀ o : Fin no, continuationFeasible m options h (observe m prior.weight o) = true)

theorem rootFeasible_iff [NeZero na] (prior : RationalBelief ns nx) (h : ℕ) :
    rootFeasible m options prior h = true ↔
      ∃ π : Belief.Behavioral (Fin na) (Fin no) (h+1), RootLegal m prior options h π := by
  simp only [rootFeasible, decide_eq_true_eq]
  constructor
  · intro hs
    classical
    have ht : ∀ o : Fin no, ∃ p : Belief.Tree (Fin na) (Fin no) h,
        treeLegal m options h (observe m prior.weight o) p = true :=
      fun o => (continuationFeasible_iff_tree m options h _).mp (hs o)
    choose roots hroots using ht
    exact ⟨selectedPolicy h roots, selected_root_legal m prior options h roots hroots⟩
  · rintro ⟨π, hp⟩ o
    obtain ⟨c, hc⟩ := nonzero_action π.1
    exact continuationFeasible_of_behavioral m options h _ (π.2 c o) (hp c hc o)

/-- Blind feasibility is a separate decision over fixed action sequences. -/
def blindFeasible : ℕ → (Joint ns nx → ℚ) → Bool
  | 0, _ => true
  | h+1, g => decide (∃ a : Fin na, Legal options g a ∧
      blindFeasible h (advance m g a) = true)

theorem blindFeasible_iff_sequence (h : ℕ) :
    ∀ g : Joint ns nx → ℚ, blindFeasible m options h g = true ↔
      ∃ seq : List (Fin na), seq.length = h ∧ seqLegal m options seq g = true := by
  induction h with
  | zero =>
    intro g
    constructor
    · intro _
      exact ⟨[], rfl, rfl⟩
    · intro _
      rfl
  | succ h ih =>
    intro g
    simp only [blindFeasible, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, ht⟩
      obtain ⟨seq, hl, hs⟩ := (ih _).mp ht
      refine ⟨a :: seq, by simp [hl], ?_⟩
      simp only [seqLegal, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ha, hs⟩
    · rintro ⟨seq, hl, hs⟩
      cases seq with
      | nil => simp at hl
      | cons a rest =>
        have hl' : rest.length = h := Nat.succ.inj hl
        simp only [seqLegal, Bool.and_eq_true, decide_eq_true_eq] at hs
        exact ⟨a, hs.1, (ih _).mpr ⟨rest, hl', hs.2⟩⟩

/-- A provisional finite arithmetic recurrence over viable actions only.
Its actual-law upper bound and attainment are the next milestone. -/
def viableValue (R : Joint ns nx → ℚ) : ℕ → (Joint ns nx → ℚ) → ℚ
  | 0, g => ∑ y, g y * R y
  | h+1, g =>
    if hne : (viableActions m options h g).Nonempty then
      (viableActions m options h g).sup' hne (fun a =>
        ∑ o, viableValue R h (observe m (advance m g a) o))
    else 0

def completeValue (R : Joint ns nx → ℚ) (h : ℕ) (g : Joint ns nx → ℚ) : Option ℚ :=
  if continuationFeasible m options h g then some (viableValue m options R h g) else none

theorem completeValue_none_iff (R : Joint ns nx → ℚ) (h : ℕ) (g : Joint ns nx → ℚ) :
    completeValue m options R h g = none ↔ continuationFeasible m options h g = false := by
  cases hf : continuationFeasible m options h g <;> simp [completeValue, hf]

/-- A legal blind sequence gives a legal observe-first tree, without
inventing information gain if no such sequence exists. -/
theorem blindFeasible_implies_rootFeasible [NeZero na] (prior : RationalBelief ns nx)
    (h : ℕ) (hb : blindFeasible m options h prior.weight = true) :
    rootFeasible m options prior h = true := by
  obtain ⟨seq, hl, hs⟩ := (blindFeasible_iff_sequence m options h prior.weight).mp hb
  subst h
  simp only [rootFeasible, decide_eq_true_eq]
  intro o
  apply (continuationFeasible_iff_tree m options seq.length _).mpr
  exact ⟨constTree seq.length seq,
    constTree_legal m options seq prior.weight prior.weight prior.nonneg prior.nonneg
      (fun _ hx => hx) hs o⟩

theorem continuationFeasible_full [NeZero na]
    (hfull : ∀ (i : Fin (ns * nx)) (a : Fin na), a ∈ options i) (h : ℕ) :
    ∀ g : Joint ns nx → ℚ, continuationFeasible m options h g = true := by
  induction h with
  | zero => intro _; rfl
  | succ h ih =>
    intro g
    apply (continuationFeasible_succ_iff m options h g).mpr
    exact ⟨0, fun y _ => hfull (jointIndex y) 0, fun o => ih _⟩

/-- Conservative recovery of the original recurrence when all menus are
full. General actual-law attainment for the filtered recurrence is separate. -/
theorem viableValue_eq_value_full [NeZero na] (R : Joint ns nx → ℚ)
    (hfull : ∀ (i : Fin (ns * nx)) (a : Fin na), a ∈ options i) (h : ℕ) :
    ∀ g : Joint ns nx → ℚ, viableValue m options R h g = value m options R h g := by
  induction h with
  | zero => intro _; rfl
  | succ h ih =>
    intro g
    have hs : viableActions m options h g = legalSet options g :=
      viableActions_eq_legalSet m options h g
        (fun a _ o => continuationFeasible_full m options hfull h _)
    simp only [viableValue, value, hs, ih]

theorem completeValue_none_iff_no_policy (R : Joint ns nx → ℚ) (h : ℕ)
    (g : Joint ns nx → ℚ) :
    completeValue m options R h g = none ↔
      ¬ (∃ π : Belief.Behavioral (Fin na) (Fin no) h, LegalB m options h g π) := by
  rw [completeValue_none_iff]
  constructor
  · intro hf hp
    have ht := (continuationFeasible_iff_behavioral m options h g).mpr hp
    simp [hf] at ht
  · intro hn
    cases hf : continuationFeasible m options h g
    · rfl
    · exact False.elim (hn ((continuationFeasible_iff_behavioral m options h g).mp hf))

end PermanssonResearch.Composition
