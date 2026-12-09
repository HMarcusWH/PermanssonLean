import PermanssonResearch.StrategicWorld.ActionTrace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Setoid.Basic

/-! Continuation interventions on a finite Markov-sufficient history state.
The label is selected before the joint draw of the next mark and state.
Every label, including the distinguished baseline, is feasible at every
state. Histories use a common stage and an explicit shared restart law. -/

namespace PermanssonResearch.HistorySemantics

open ActionTrace
open scoped Classical

variable {S J M Q : Type*} [Fintype S] [Fintype M]

structure Protocol (S J M Q : Type*) [Fintype S] [Fintype M] where
  readout : S → Q
  baseline : J
  row : J → S → Row (M × S)

/-- State after a specified number of baseline steps, with initial law fixed. -/
noncomputable def pastLaw (p : Protocol S J M Q) (initial : Row S) : ℕ → Row S
  | 0 => initial
  | n + 1 => (pastLaw p initial n).bind fun s => (p.row p.baseline s).map Prod.snd

/-- All members of this type have positive probability at this same stage. -/
abbrev Supported (p : Protocol S J M Q) (initial : Row S) (stage : ℕ) :=
  {s : S // 0 < (pastLaw p initial stage).mass s}

/-- A fixed schedule of interventions gives the complete marked word law. -/
noncomputable def future (p : Protocol S J M Q) :
    (n : ℕ) → (Fin n → J) → S → Row (Fin n → M)
  | 0, _, _ => by classical exact Row.pure Fin.elim0
  | n + 1, labels, s => (p.row (labels 0) s).bind fun e =>
      (future p n (Fin.tail labels) e.2).map (fun w => Fin.cons (α := fun _ => M) e.1 w)

noncomputable def signature (p : Protocol S J M Q) (n : ℕ) (s : S) :=
  (p.readout s, fun j : J => (future p n (fun _ => j) s).mass)

noncomputable def signatureSetoid (p : Protocol S J M Q) (n : ℕ) : Setoid S :=
  Setoid.ker (signature p n)

/-- A competitor preserving the complete signature refines its partition. -/
theorem signature_minimal {V : Type*} (p : Protocol S J M Q) (n : ℕ)
    (encode : S → V) (decode : V → Q × (J → (Fin n → M) → ℝ))
    (preserves : ∀ s, decode (encode s) = signature p n s) {s t : S}
    (h : encode s = encode t) : (signatureSetoid p n).r s t :=
  (preserves s).symm.trans ((congrArg decode h).trans (preserves t))

/-- Event probabilities in each marked continuation, including all correlations. -/
noncomputable def eventProfile (p : Protocol S J M Q) (n : ℕ) (s : S)
    (j : J) (e : Finset (Fin n → M)) : ℝ :=
  ∑ w ∈ e, (future p n (fun _ => j) s).mass w

/-- Finite sup distance on labels and events is maximum total variation. -/
noncomputable def discrepancy [Fintype J] (p : Protocol S J M Q) (n : ℕ) (s t : S) :=
  dist (eventProfile p n s) (eventProfile p n t)

theorem discrepancy_self [Fintype J] (p : Protocol S J M Q) (n : ℕ) (s : S) :
    discrepancy p n s s = 0 := dist_self _

theorem discrepancy_symm [Fintype J] (p : Protocol S J M Q) (n : ℕ) (s t : S) :
    discrepancy p n s t = discrepancy p n t s := dist_comm _ _

theorem discrepancy_triangle [Fintype J] (p : Protocol S J M Q) (n : ℕ) (s t u : S) :
    discrepancy p n s u ≤ discrepancy p n s t + discrepancy p n t u := dist_triangle _ _ _

theorem signature_eq_iff [Fintype J] (p : Protocol S J M Q) (n : ℕ) (s t : S) :
    signature p n s = signature p n t ↔
      p.readout s = p.readout t ∧ discrepancy p n s t = 0 := by
  classical
  simp only [discrepancy, dist_eq_zero, signature, Prod.mk.injEq]
  constructor
  · rintro ⟨h, laws⟩
    refine ⟨h, ?_⟩
    funext j e
    unfold eventProfile
    rw [congrFun laws j]
  · rintro ⟨h, events⟩
    refine ⟨h, ?_⟩
    funext j w
    simpa [eventProfile] using congrFun (congrFun events j) {w}

end PermanssonResearch.HistorySemantics
