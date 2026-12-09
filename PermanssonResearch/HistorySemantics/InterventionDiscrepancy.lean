import PermanssonResearch.HistorySemantics.Signature
import PermanssonResearch.Perturbation.ProductActionError

namespace PermanssonResearch.HistorySemantics

open ActionTrace PermanssonLean.ProbabilitySupport MeasureTheory
open scoped Classical

variable {S J M Q : Type*} [Fintype S] [Fintype M]

/-- Every checked row is the actual law of the complete marked word. Summing
absolute differences over the whole word type yields its event TV. -/
theorem future_eventTV_halfL1 (p : Protocol S J M Q) (n : ℕ) (s t : S) (j : J)
    [MeasurableSpace (Fin n → M)] [MeasurableSingletonClass (Fin n → M)] :
    eventTotalVariation (future p n (fun _ => j) s).measure
      (future p n (fun _ => j) t).measure =
      (∑ w, |(future p n (fun _ => j) s).mass w - (future p n (fun _ => j) t).mass w|) / 2 :=
  (ApproxEquilibrium.eventTV_eq_rowTV _ _).trans (ApproxEquilibrium.rowTV_half_l1 _ _)

variable [Fintype J]

/-- An exact budget holds exactly when it bounds every label and every
observable event. No undefined intervention can be assigned a zero row. -/
theorem discrepancy_le_iff (p : Protocol S J M Q) (n : ℕ) (s t : S) {b : ℝ} (hb : 0 ≤ b) :
    discrepancy p n s t ≤ b ↔ ∀ j e, |eventProfile p n s j e - eventProfile p n t j e| ≤ b := by
  simp only [discrepancy, dist_pi_le_iff hb, Real.dist_eq]

private theorem real_finset {W : Type*} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] (r : Row W) (e : Finset W) :
    r.measure.real (e : Set W) = ∑ w ∈ e, r.mass w := by
  classical
  rw [← integral_indicator_one (μ := r.measure) e.measurableSet, ← Row.expect_eq_integral]
  simp [Row.expect, Set.indicator, mul_ite]

/-- Receiving-side binding of the exact half-L1 number for every label to the
same maximum TV budget used by the complete predictive signature. -/
theorem discrepancy_le_iff_halfL1 (p : Protocol S J M Q) (n : ℕ) (s t : S)
    [MeasurableSpace (Fin n → M)] [MeasurableSingletonClass (Fin n → M)] {b : ℝ} (hb : 0 ≤ b) :
    discrepancy p n s t ≤ b ↔ ∀ j : J,
      (∑ w, |(future p n (fun _ => j) s).mass w - (future p n (fun _ => j) t).mass w|) / 2 ≤ b := by
  classical
  simp_rw [← future_eventTV_halfL1]
  rw [discrepancy_le_iff _ _ _ _ hb]
  constructor
  · intro h j
    apply csSup_le (eventTVCandidates_nonempty _ _)
    rintro a ⟨e, _, rfl⟩
    let es := e.toFinite.toFinset
    have hs : (es : Set (Fin n → M)) = e := Set.Finite.coe_toFinset _
    rw [← hs, real_finset, real_finset]
    exact h j es
  · intro h j e
    unfold eventProfile
    rw [← real_finset, ← real_finset]
    exact (abs_measureReal_sub_le_eventTotalVariation _ _ e.measurableSet).trans (h j)

end PermanssonResearch.HistorySemantics
