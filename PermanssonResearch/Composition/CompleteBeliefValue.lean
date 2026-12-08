import PermanssonResearch.Composition.BeliefContinuationFeasibility
import PermanssonResearch.Composition.BoundBeliefComposition

/-! Complete observe-first optimization on finite hidden-support menus. Each
branch carries its unnormalized mass. Feasibility is tested before assigning
a numerical optimum, including when all possible returns are negative. -/
namespace PermanssonResearch.Composition

open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
open PermanssonResearch.ReverseSolver
open MeasureTheory
set_option autoImplicit false

variable {ns nx na no : ℕ} (m : RationalObservationInput ns nx na no)
  (options : Fin (ns * nx) → Finset (Fin na)) (R : Joint ns nx → ℚ)

/-- Every feasible continuation admits a complete deterministic maximizing tree. -/
theorem viableValue_attained (h : ℕ) :
    ∀ g : Joint ns nx → ℚ, continuationFeasible m options h g = true →
      ∃ p : Belief.Tree (Fin na) (Fin no) h, treeLegal m options h g p = true ∧
        treeValue m R h g p = viableValue m options R h g := by
  induction h with
  | zero => intro g _; exact ⟨PUnit.unit, rfl, rfl⟩
  | succ h ih =>
    intro g hf
    have hne := (continuationFeasible_iff_nonempty m options h g).mp hf
    obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hne
      (fun b => ∑ o, viableValue m options R h (observe m (advance m g b) o))
    obtain ⟨hl, hs⟩ := (viableActions_iff m options h g a).mp ha
    choose children hlegal hval using fun o => ih _ (hs o)
    refine ⟨(a, children), ?_, ?_⟩
    · simp only [treeLegal, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl, hlegal⟩
    · simp only [treeValue, viableValue, hne, ↓reduceDIte]
      exact (Finset.sum_congr rfl (fun o _ => hval o)).trans hmax.symm

variable (prior : RationalBelief ns nx)

/-- The behavioral upper bound on a physical continuation of the actual
chronological law, with arbitrary nonnegative (possibly zero) forward mass. -/
theorem expect_le_viableValue (h : ℕ) :
    ∀ (t : ℕ) (g : Joint ns nx → ℚ) (π : Belief.Behavioral (Fin na) (Fin no) h),
      (∀ y, 0 ≤ g y) → LegalB m options h g π →
      expectFrom m prior R (fun z => (g z : ℝ)) h (t + 1) π ≤ (viableValue m options R h g : ℝ) := by
  induction h with
  | zero =>
    intro t g π _ _
    simp [expectFrom, Belief.Model.stateValue, viableValue]
  | succ h ih =>
    intro t g π hg hπ
    rw [expectFrom_succ]
    simp only [num_succ]
    calc
      _ ≤ ∑ c, π.1.weight c * (viableValue m options R (h+1) g : ℝ) := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : π.1.weight c = 0
        · simp [hc]
        · obtain ⟨hl, hs⟩ := hπ c hc
          have hm : c ∈ viableActions m options h g :=
            (viableActions_iff m options h g c).mpr
              ⟨hl, fun o => continuationFeasible_of_behavioral m options h _ _ (hs o)⟩
          have hn : (viableActions m options h g).Nonempty := ⟨c, hm⟩
          apply mul_le_mul_of_nonneg_left _ (π.1.nonneg c)
          calc
            _ ≤ ∑ o, (viableValue m options R h (observe m (advance m g c) o) : ℝ) :=
              Finset.sum_le_sum (fun o _ => ih (t+1) _ _
                (observe_nonneg m _ (advance_nonneg m g hg c) o) (hs o))
            _ = ((∑ o, viableValue m options R h (observe m (advance m g c) o) : ℚ) : ℝ) := by
              push_cast; rfl
            _ ≤ _ := by
              simp only [viableValue, hn, ↓reduceDIte]
              exact_mod_cast Finset.le_sup'
                (fun b => ∑ o, viableValue m options R h (observe m (advance m g b) o)) hm
      _ = _ := by rw [← Finset.sum_mul, π.1.sum_one, one_mul]

/-- The observation branches already contain their initial mass. -/
def rootViableValue (h : ℕ) : ℚ :=
  ∑ o, viableValue m options R h (observe m prior.weight o)

def completeRootValue (h : ℕ) : Option ℚ :=
  if rootFeasible m options prior h then some (rootViableValue m options R prior h) else none

variable [NeZero na]

theorem completeRootValue_none_iff (h : ℕ) :
    completeRootValue m options R prior h = none ↔
      ¬ ∃ π : Belief.Behavioral (Fin na) (Fin no) (h+1), RootLegal m prior options h π := by
  rw [← rootFeasible_iff m options prior h]
  cases hf : rootFeasible m options prior h <;> simp [completeRootValue, hf]

theorem actualValue_le_rootViableValue (h : ℕ)
    (π : Belief.Behavioral (Fin na) (Fin no) (h+1)) (hπ : RootLegal m prior options h π) :
    actualValue m prior R h π ≤ (rootViableValue m options R prior h : ℝ) := by
  rw [actualValue_eq]
  calc
    _ ≤ ∑ c, π.1.weight c * (rootViableValue m options R prior h : ℝ) := by
      apply Finset.sum_le_sum
      intro c _
      by_cases hc : π.1.weight c = 0
      · simp [hc]
      · apply mul_le_mul_of_nonneg_left _ (π.1.nonneg c)
        unfold rootViableValue
        push_cast
        exact Finset.sum_le_sum (fun o _ => expect_le_viableValue m options R prior h 0 _ _
          (observe_nonneg m prior.weight prior.nonneg o) (hπ c hc o))
    _ = _ := by rw [← Finset.sum_mul, π.1.sum_one, one_mul]

/-- Checks the exact selected trees, return and all terminal entries together. -/
def CompleteTreeChecks (h : ℕ) (roots : Fin no → Belief.Tree (Fin na) (Fin no) h)
    (D : ℚ) (law : Joint ns nx → ℚ) : Prop :=
  completeRootValue m options R prior h = some D ∧
  (∑ o, treeValue m R h (observe m prior.weight o) (roots o)) = D ∧
  (∀ o, treeLegal m options h (observe m prior.weight o) (roots o) = true) ∧
  ∀ z, (∑ o, treeLaw m h (observe m prior.weight o) (roots o) z) = law z

instance (h : ℕ) (roots : Fin no → Belief.Tree (Fin na) (Fin no) h) (D : ℚ)
    (law : Joint ns nx → ℚ) : Decidable (CompleteTreeChecks m options R prior h roots D law) := by
  unfold CompleteTreeChecks
  infer_instance

/-- Produce a checked receipt for every feasible root. Ties can select
different trees, so the terminal law comes from the same witness. -/
theorem completeRootValue_has_receipt (h : ℕ) (D : ℚ)
    (hf : completeRootValue m options R prior h = some D) :
    ∃ (roots : Fin no → Belief.Tree (Fin na) (Fin no) h) (law : Joint ns nx → ℚ),
      CompleteTreeChecks m options R prior h roots D law := by
  have hr : rootFeasible m options prior h = true := by
    cases he : rootFeasible m options prior h <;> simp_all [completeRootValue]
  have hd : rootViableValue m options R prior h = D := by
    simpa [completeRootValue, hr] using hf
  have hs : ∀ o, continuationFeasible m options h (observe m prior.weight o) = true :=
    of_decide_eq_true hr
  choose roots hlegal hval using fun o => viableValue_attained m options R h _ (hs o)
  refine ⟨roots, fun z => ∑ o, treeLaw m h (observe m prior.weight o) (roots o) z,
    hf, ?_, hlegal, fun _ => rfl⟩
  exact (Finset.sum_congr rfl (fun o _ => hval o)).trans hd

/-- The upper bound, legality, attained return, actual terminal probabilities
and exact source menus refer to a single checked subject and witness. -/
theorem completeTreeChecks_sound (h : ℕ) (roots : Fin no → Belief.Tree (Fin na) (Fin no) h)
    (D : ℚ) (law : Joint ns nx → ℚ) (hexact : AdmittedExactly m.worldInput options)
    (hc : CompleteTreeChecks m options R prior h roots D law) :
    AdmittedExactly m.worldInput options ∧
    (∀ π : Belief.Behavioral (Fin na) (Fin no) (h+1), RootLegal m prior options h π →
      actualValue m prior R h π ≤ (D : ℝ)) ∧
    RootLegal m prior options h (selectedPolicy h roots) ∧
    actualValue m prior R h (selectedPolicy h roots) = (D : ℝ) ∧
    ∀ z : Joint ns nx,
      (∫ q, (if Belief.Model.terminal (h+1) q.1 q.2 = z then (1 : ℝ) else 0)
        ∂((model m prior).chronologicalLaw (h+1) 0 (realPrior prior)
          (selectedPolicy h roots)).pmf.toMeasure) = (law z : ℝ) := by
  classical
  obtain ⟨hf, ht, hl, hlaw⟩ := hc
  have hd : rootViableValue m options R prior h = D := by
    cases he : rootFeasible m options prior h <;> simp_all [completeRootValue]
  refine ⟨hexact, fun π hp => hd ▸ actualValue_le_rootViableValue m options R prior h π hp,
    selected_root_legal m prior options h roots hl, ?_, ?_⟩
  · rw [actualValue_tree, ht]
  · intro z
    have hv := actualValue_tree m prior (fun w => if w = z then 1 else 0) h roots
    simp only [treeValue_eq_law, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hv
    rw [← hlaw z]
    convert hv using 1
    simp only [actualValue]
    congr 1
    funext q
    split_ifs <;> simp

theorem fullMenu_completeTreeChecks (hfull : ∀ i : Fin (ns * nx), ∀ a : Fin na, a ∈ options i)
    (h : ℕ) (roots : Fin no → Belief.Tree (Fin na) (Fin no) h) (D : ℚ) (law : Joint ns nx → ℚ)
    (hold : TreeChecks m options R prior.weight h roots D law) :
    CompleteTreeChecks m options R prior h roots D law := by
  have hf : rootFeasible m options prior h = true := by
    apply decide_eq_true
    exact fun _ => continuationFeasible_full m options hfull h _
  obtain ⟨hv, ht, hl, hz⟩ := hold
  refine ⟨?_, ht, hl, hz⟩
  simp only [completeRootValue, hf, ↓reduceIte, Option.some.injEq, rootViableValue]
  simpa only [viableValue_eq_value_full m options R hfull] using hv

end PermanssonResearch.Composition
