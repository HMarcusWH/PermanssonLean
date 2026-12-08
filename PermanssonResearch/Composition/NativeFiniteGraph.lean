import PermanssonResearch.Composition.ApproxQuotientComposition
import PermanssonResearch.Composition.CompleteBlindValue
import PermanssonResearch.Composition.ObserveFirstResidence

/-! A checked coarse-model role supplies the exact controlled source of the
observe-first calculation. The quotient's induced matrix is a consequence of
that source. The controller uses the source menus and controlled transitions. -/
namespace PermanssonResearch.Composition
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
open PermanssonResearch.ReverseSolver
open MeasureTheory
set_option autoImplicit false

inductive CoarseRole where
  | originalBase | originalTreated | approximateBase | approximateTreated
  deriving DecidableEq, Repr

variable {ns nx ms mx na no : ℕ}

def CoarseRole.source (r : CoarseRole) (w : CoarseCQ1Inputs ms mx na) :=
  match r with
  | .originalBase => w.base
  | .originalTreated => w.treated
  | .approximateBase => w.approxBase
  | .approximateTreated => w.approxTreated

def CoarseRole.matrix (r : CoarseRole) (d : ApproxQuotientData ns nx ms mx) :=
  match r with
  | .originalBase => d.geometry.K0
  | .originalTreated => d.geometry.K1
  | .approximateBase => d.geometry.A0
  | .approximateTreated => d.geometry.A1

theorem CoarseRole.bound (r : CoarseRole) (d : ApproxQuotientData ns nx ms mx)
    (w : CoarseCQ1Inputs ms mx na) (hs : CoarseSourceBound d.geometry w) :
    r.matrix d = inducedMatrix (r.source w) := by
  cases r
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

theorem native_graph_checked [NeZero na] (p : FiniteProviderPayload ns nx na)
    (tables : PrefixBudgetTables (ns*nx)) (d : ApproxQuotientData ns nx ms mx)
    (w : CoarseCQ1Inputs ms mx na) (r : CoarseRole)
    (he : ∀ i, providerExternal p i) (hr : ∀ i, providerReceiptValid p i)
    (hc : checkPropertyTables p tables = true) (ha : CoarseSourceAdmissible p w)
    (hq : checkApproxComposition p d w = true)
    (m : RationalObservationInput ms mx na no) (source : m.worldInput = r.source w)
    (options : Fin (ms*mx) → Finset (Fin na)) (menu : AdmittedExactly m.worldInput options)
    (reward : Joint ms mx → ℚ) (prior : RationalBelief ms mx) (h : ℕ)
    (roots : Fin no → Belief.Tree (Fin na) (Fin no) h) (value : ℚ) (law : Joint ms mx → ℚ)
    (hb : CompleteTreeChecks m options reward prior h roots value law)
    {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (monitor : FiniteMonitor.Monitor (Fin na) (ms*mx) S)
    (event : Fin (ms*mx) → List (Fin na × Fin (ms*mx)) → Bool)
    (binding : TraceEventBinding monitor event) :
    ComposedApproxQuotientGuarantee p tables d w ∧
    r.matrix d = inducedMatrix m.worldInput ∧
    (∀ π : Belief.Behavioral (Fin na) (Fin no) (h+1), RootLegal m prior options h π →
      actualValue m prior reward h π ≤ (value : ℝ)) ∧
    RootLegal m prior options h (selectedPolicy h roots) ∧
    actualValue m prior reward h (selectedPolicy h roots) = (value : ℝ) ∧
    (∀ z : Joint ms mx,
      (∫ q, (if Belief.Model.terminal (h+1) q.1 q.2 = z then (1 : ℝ) else 0)
        ∂((model m prior).chronologicalLaw (h+1) 0 (realPrior prior)
          (selectedPolicy h roots)).pmf.toMeasure) = (law z : ℝ)) ∧
    ObserveFirstResidence.hiddenReward m prior monitor h (selectedPolicy h roots) =
      ObserveFirstResidence.physicalProbability m prior event h (selectedPolicy h roots) := by
  have up := approx_quotient_after_pipeline p tables d w he hr hc ha hq
  have belief := completeTreeChecks_sound m options reward prior h roots value law menu hb
  exact ⟨up, by simpa only [source] using r.bound d w up.2.sourceBound, belief.2.1,
    belief.2.2.1, belief.2.2.2.1, belief.2.2.2.2,
    ObserveFirstResidence.hidden_event_probability m prior monitor event binding h _⟩

end PermanssonResearch.Composition
