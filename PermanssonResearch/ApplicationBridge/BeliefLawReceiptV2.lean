import PermanssonResearch.Composition.CompleteBlindValue
import PermanssonResearch.PartialObservation.FiniteBeliefCorrespondence

/-! Typed receiving guarantee for complete finite observation-history laws.

All optimization and blind-comparator results reuse the existing option-valued
complete-continuation proofs. The installed source adapter instantiates their
actual finite kernels and the initial/successor chronology correspondences.
No nonatomic posterior version or a.e. legality premise is inferred from a
finite singleton calculation.
-/
namespace PermanssonResearch.ApplicationBridge.BeliefLawReceiptV2

open MeasureTheory
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
open PermanssonResearch.Composition
open PermanssonResearch.ReverseSolver

set_option autoImplicit false

variable {ns nx na no : ℕ}
  (m : RationalObservationInput ns nx na no)
  (prior : RationalBelief ns nx)
  (options : Fin (ns * nx) → Finset (Fin na))
  (reward : Joint ns nx → ℚ)

/-- Menu, complete optimum, actual selected law and full behavioral bound
refer to the same original model, prior, horizon and selected policy tree. -/
structure CompleteLawGuarantee [NeZero na] (h : ℕ)
    (roots : Fin no → Belief.Tree (Fin na) (Fin no) h)
    (D : ℚ) (law : Joint ns nx → ℚ) : Prop where
  menu : AdmittedExactly m.worldInput options
  complete : completeRootValue m options reward prior h = some D
  bound : ∀ π : Belief.Behavioral (Fin na) (Fin no) (h+1),
    RootLegal m prior options h π → actualValue m prior reward h π ≤ (D : ℝ)
  legal : RootLegal m prior options h (selectedPolicy h roots)
  attained : actualValue m prior reward h (selectedPolicy h roots) = (D : ℝ)
  terminal : ∀ z : Joint ns nx,
    (∫ q, (if Belief.Model.terminal (h+1) q.1 q.2 = z then (1 : ℝ) else 0)
      ∂((model m prior).chronologicalLaw (h+1) 0 (realPrior prior)
        (selectedPolicy h roots)).pmf.toMeasure) = (law z : ℝ)

theorem checked_complete_law [NeZero na] (h : ℕ)
    (roots : Fin no → Belief.Tree (Fin na) (Fin no) h)
    (D : ℚ) (law : Joint ns nx → ℚ)
    (menus : AdmittedExactly m.worldInput options)
    (checked : CompleteTreeChecks m options reward prior h roots D law) :
    CompleteLawGuarantee m prior options reward h roots D law := by
  have actual := completeTreeChecks_sound m options reward prior h roots D law menus checked
  exact ⟨actual.1, checked.1, actual.2.1, actual.2.2.1, actual.2.2.2.1, actual.2.2.2.2⟩

end PermanssonResearch.ApplicationBridge.BeliefLawReceiptV2
