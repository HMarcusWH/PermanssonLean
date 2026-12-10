import PermanssonResearch.Compatibility.FFBBPObservation
import PermanssonResearch.ApplicationBridge.HistoryQuotientReceiptV2
import PermanssonResearch.ApplicationBridge.BeliefLawReceiptV2
import PermanssonResearch.ReverseSolver.BeliefChronology

/-! Finite history fibers retain the full hidden atom and monitor until the
requested readout is taken. A zero history has no normalized receiving row.
All statements use actual full atom laws. Neither equality of marginals nor
an arbitrary default at a null observation replaces these hypotheses.
-/
namespace PermanssonResearch.Compatibility.HistoryLawV2

open PermanssonResearch.ActionTrace
open PermanssonResearch.Compatibility.FiniteLaw
open scoped BigOperators Classical

set_option autoImplicit false

variable {A H Z : Type} [Fintype A] [DecidableEq A]
  [Fintype H] [DecidableEq H] [Fintype Z] [DecidableEq Z]

def historyAtoms (xs : List (A × ℕ)) (history : A → H) (h : H) : List (A × ℕ) :=
  xs.filter (fun a => decide (history a.1 = h))

/-- History conditioning is defined only with the positive full cylinder
normalizer. Repeated raw atoms continue to contribute their full counts. -/
noncomputable def historyRow (xs : List (A × ℕ)) (history : A → H) (h : H)
    (positive : 0 < total (historyAtoms xs history h)) : Row A :=
  row (historyAtoms xs history h) positive

theorem history_atom (xs : List (A × ℕ)) (history : A → H) (h : H)
    (positive : 0 < total (historyAtoms xs history h)) (a : A) :
    (historyRow xs history h positive).mass a =
      (if history a = h then (atomCount xs a : ℝ) else 0) /
        (total (historyAtoms xs history h) : ℝ) := by
  simpa only [historyRow, historyAtoms, decide_eq_true_eq] using
    conditioned_atom xs (fun a => decide (history a = h)) a positive

theorem null_history_has_no_row (xs : List (A × ℕ)) (history : A → H) (h : H)
    (zero : total (historyAtoms xs history h) = 0) :
    ¬ 0 < total (historyAtoms xs history h) := by omega

/-- Erasing a monitor is an explicit pushforward after conditioning; the
original hidden event can still be scored before this information is lost. -/
theorem conditional_readout (xs : List (A × ℕ)) (history : A → H) (h : H)
    (positive : 0 < total (historyAtoms xs history h)) (readout : A → Z) (score : Z → ℝ) :
    ((historyRow xs history h positive).map readout).expect score =
      ∑ a, (if history a = h then (atomCount xs a : ℝ) else 0) /
        (total (historyAtoms xs history h) : ℝ) * score (readout a) := by
  rw [Row.expect_map]
  unfold Row.expect
  apply Finset.sum_congr rfl
  intro a _
  rw [history_atom]

/-- Equality must hold on the complete original histories. Positive history
and posterior conclusions are then transported on the same history fiber. -/
theorem equal_history_posteriors (xs ys : List (A × ℕ)) (history : A → H) (h : H)
    (hx : 0 < total (historyAtoms xs history h))
    (hy : 0 < total (historyAtoms ys history h))
    (same : ∀ a, atomCount (historyAtoms xs history h) a * total (historyAtoms ys history h) =
      atomCount (historyAtoms ys history h) a * total (historyAtoms xs history h)) :
    ∀ a, (historyRow xs history h hx).mass a = (historyRow ys history h hy).mass a :=
  ratio_agreement _ _ hx hy same

section ActualChronologicalLaw

open MeasureTheory PermanssonResearch.ReverseSolver.Belief

variable {C O : Type*} [Fintype C] [Fintype O] [Nonempty C]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- `Z` may be the full hidden-state/monitor product. The policy sees only
the observable history. The denominator is the probability of that complete
history under the same chronological process, not a product of marginals. -/
theorem actual_history_posterior (model : Model Z C O)
    (policy : ObservationPolicy C O) (time : ℕ) (past : List (C × O))
    (prior : Distribution Z) (history : List (C × O)) (endpoint : Z)
    (positive : Model.actionWeight policy time past history * model.likelihood time prior history ≠ 0) :
    (∫ q, (if Samples.observable history.length q.2 = history ∧
      Model.terminal history.length q.1 q.2 = endpoint then (1 : ℝ) else 0)
      ∂(model.chronologicalLaw history.length time prior
        (policy.unfold history.length time past)).pmf.toMeasure) /
    (∫ q, (if Samples.observable history.length q.2 = history then (1 : ℝ) else 0)
      ∂(model.chronologicalLaw history.length time prior
        (policy.unfold history.length time past)).pmf.toMeasure) =
      (model.filter time prior history).weight endpoint := by
  -- The provider uses classical endpoint decidability, whereas this section
  -- also has a supplied DecidableEq Z. Transport the indicator pointwise.
  have hnum :
      (fun q : Z × Samples Z C O history.length =>
        if Samples.observable history.length q.2 = history ∧
          Model.terminal history.length q.1 q.2 = endpoint then (1 : ℝ) else 0) =
      (fun q : Z × Samples Z C O history.length =>
        @ite ℝ (Samples.observable history.length q.2 = history ∧
          Model.terminal history.length q.1 q.2 = endpoint)
          (@instDecidableAnd
            (Samples.observable history.length q.2 = history)
            (Model.terminal history.length q.1 q.2 = endpoint)
            (inferInstance : Decidable (Samples.observable history.length q.2 = history))
            (Classical.propDecidable _)) 1 0) := by
    funext q
    by_cases h : Samples.observable history.length q.2 = history ∧
        Model.terminal history.length q.1 q.2 = endpoint
    · simp only [if_pos h]
    · simp only [if_neg h]
  rw [hnum]
  exact model.actual_history_conditional policy time past prior history endpoint positive

end ActualChronologicalLaw

end PermanssonResearch.Compatibility.HistoryLawV2
