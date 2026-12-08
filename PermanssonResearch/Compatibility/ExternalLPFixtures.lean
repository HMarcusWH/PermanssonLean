import PermanssonResearch.Compatibility.ExternalLPStandardForm

namespace PermanssonResearch.Compatibility.ExternalLPFixtures
open PermanssonResearch.Compatibility.ExternalLPStandardForm
open PermanssonResearch.ApplicationBridge.LinearProgramReceipt

private def oneRow : Fin 1 → Fin 1 → ℚ := fun _ _ => 1

/-- Maximize x on [-1,2]. The shifted optimum is 3 and its slack is zero. -/
theorem interval_maximum :
    feasible oneRow (fun _ => 3) (join (fun _ => 3) (fun _ => 0)) ∧
    dualFeasible oneRow (fun _ => 1) (fun _ => 1) ∧
    objective (fun _ : Fin 1 => (1 : ℚ)) (fun _ => 3 + -1) = 2 := by
  rw [feasible_iff]
  norm_num [primalFeasible, dualFeasible, join, slack, oneRow, objective]

/-- Minimize x on the same interval. The signed normalized cost and offset both reverse. -/
theorem interval_minimum :
    feasible oneRow (fun _ => 3) (join (fun _ => 0) (fun _ => 3)) ∧
    dualFeasible oneRow (fun _ => -1) (fun _ => 0) ∧
    (-1 : ℚ) * (1 - 0) = -1 := by
  rw [feasible_iff]
  norm_num [primalFeasible, dualFeasible, join, slack, oneRow]

theorem positive_foreign_multiplier_rejected :
    ¬ (∀ k : Col 1 1, (∑ i : Fin 1, (1 : ℚ) * B oneRow i k) ≤ cost (fun _ => 1) k) := by
  intro h
  have bad := h (.inr 0)
  norm_num [B, cost] at bad

theorem changed_slack_rejected :
    ¬ feasible oneRow (fun _ => 3) (join (fun _ => 3) (fun _ => 1)) := by
  intro h
  have bad := ((feasible_iff ..).1 h).2 0
  norm_num [oneRow, join, slack] at bad

theorem strictly_infeasible :
    ¬ ∃ z, primalFeasible oneRow (fun _ => -1) z := by
  apply reflect_infeasible _ _ (fun _ => 1)
  · apply (farkas_iff ..).2
    norm_num [oneRow]
  · norm_num [dualBound]

end PermanssonResearch.Compatibility.ExternalLPFixtures
