import PermanssonResearch.HistorySemantics.Signature

namespace PermanssonResearch.HistorySemantics.Countermodels

open ActionTrace

/-- Two observed history states share one readout. A baseline emits false
from both. A treatment emits the history bit. -/
noncomputable def experiment : Protocol Bool Bool Bool Unit where
  readout := fun _ => ()
  baseline := false
  row := fun j s => Row.pure (j && s, s)

/-- Evaluate the actual complete one-tick future at its first mark. -/
theorem one_tick (j s : Bool) (g : Bool → ℝ) :
    (future experiment 1 (fun _ => j) s).expect (fun w => g (w 0)) = g (j && s) := by
  simp [future, experiment]

theorem same_baseline_score (g : Bool → ℝ) :
    (future experiment 1 (fun _ => false) false).expect (fun w => g (w 0)) =
    (future experiment 1 (fun _ => false) true).expect (fun w => g (w 0)) := by
  simp [one_tick]

theorem separated_treatment :
    signature experiment 1 false ≠ signature experiment 1 true := by
  intro heq
  let g : Bool → ℝ := fun m => if m then 1 else 0
  have law := congrFun (congrArg Prod.snd heq) true
  have a := one_tick true false g
  have b := one_tick true true g
  unfold Row.expect at a b
  change (future experiment 1 (fun _ => true) false).mass =
    (future experiment 1 (fun _ => true) true).mass at law
  rw [law] at a
  rw [a] at b
  norm_num [g] at b

end PermanssonResearch.HistorySemantics.Countermodels
