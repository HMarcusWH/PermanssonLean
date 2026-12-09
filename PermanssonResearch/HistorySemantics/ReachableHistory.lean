import PermanssonResearch.HistorySemantics.Signature

namespace PermanssonResearch.HistorySemantics

open ActionTrace

variable {S J M Q : Type*} [Fintype S] [Fintype M]

/-- Comparison API for supported point restarts on a common baseline law and
stage. A fixed sufficient state determines its explicitly restarted future. -/
noncomputable def supportedSignature (p : Protocol S J M Q) (initial : Row S)
    (stage horizon : ℕ) (s : Supported p initial stage) :=
  signature p horizon s.val

theorem supported_signature_iff [Fintype J] (p : Protocol S J M Q) (initial : Row S)
    (stage horizon : ℕ) (s t : Supported p initial stage) :
    supportedSignature p initial stage horizon s = supportedSignature p initial stage horizon t ↔
      p.readout s.val = p.readout t.val ∧ discrepancy p horizon s.val t.val = 0 :=
  signature_eq_iff p horizon _ _

end PermanssonResearch.HistorySemantics
