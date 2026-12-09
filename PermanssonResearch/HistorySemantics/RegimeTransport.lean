import PermanssonResearch.HistorySemantics.FiniteRefinement

/-! Exact transport of marked finite path functionals with a terminal readout. -/
namespace PermanssonResearch.HistorySemantics

open ActionTrace
open scoped Classical

variable {S J M Q : Type*} [Fintype S] [Fintype M]
variable (p : Protocol S J M Q)

noncomputable def coarseProtocol : Protocol (Quotient (stablePartition p)) J M Q := by
  classical
  exact {
    readout := Quotient.lift p.readout (fun _ _ h => stablePartition_readout p h)
    baseline := p.baseline
    row := fun j c => (p.row j c.out).map (fun e => (e.1, Quotient.mk (stablePartition p) e.2))
  }

/-- Full joint marked/class row intertwining, for every test function. -/
theorem coarse_intertwines (j : J) (s : S)
    (test : M × Quotient (stablePartition p) → ℝ) :
    ((coarseProtocol p).row j (Quotient.mk _ s)).expect test =
      (p.row j s).expect (fun e => test (e.1, Quotient.mk _ e.2)) := by
  classical
  rw [coarseProtocol, Row.expect_map]
  have h : (stablePartition p).r (Quotient.mk (stablePartition p) s).out s :=
    Quotient.exact (Quotient.out_eq _)
  have heq : (refinesStep p (stablePartition p)).r (Quotient.mk (stablePartition p) s).out s := by
    rwa [stablePartition_fixed]
  exact heq.2 j _ (fun m _ _ hxy => congrArg (fun c => test (m,c)) (Quotient.sound hxy))

/-- The state monitor is part of the terminal readout. Marks remain available
to the path score at every time. -/
noncomputable def markedValue (p : Protocol S J M Q) :
    (n : ℕ) → (Fin n → J) → ((Fin n → M) → Q → ℝ) → S → ℝ
  | 0, _, g, s => g Fin.elim0 (p.readout s)
  | n+1, labels, g, s => (p.row (labels 0) s).expect fun e =>
      markedValue p n (Fin.tail labels) (fun w q => g (Fin.cons (α := fun _ => M) e.1 w) q) e.2

theorem markedValue_transport (n : ℕ) (labels : Fin n → J) (g : (Fin n → M) → Q → ℝ)
    (s : S) : markedValue (coarseProtocol p) n labels g (Quotient.mk _ s) =
      markedValue p n labels g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [markedValue, coarse_intertwines]
    apply congrArg ((p.row (labels 0) s).expect)
    funext e
    exact ih _ _ _

/-- The arithmetic recursion is expectation under the actual marked word law. -/
theorem future_expect (n : ℕ) (labels : Fin n → J) (g : (Fin n → M) → ℝ) (s : S) :
    (future p n labels s).expect g = markedValue p n labels (fun w _ => g w) s := by
  induction n generalizing s with
  | zero => simp [future, markedValue]
  | succ n ih =>
    simp only [future, markedValue, Row.expect_bind, Row.expect_map]
    apply congrArg ((p.row (labels 0) s).expect)
    funext e
    exact ih _ _ _

theorem coarse_future_expect (n : ℕ) (labels : Fin n → J) (g : (Fin n → M) → ℝ) (s : S) :
    (future (coarseProtocol p) n labels (Quotient.mk _ s)).expect g =
      (future p n labels s).expect g := by
  rw [future_expect, future_expect, markedValue_transport]

end PermanssonResearch.HistorySemantics
