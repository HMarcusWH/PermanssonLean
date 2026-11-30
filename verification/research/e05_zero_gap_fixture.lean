import PermanssonResearch.Specialized.GramDegeneracy
import PermanssonResearch.Specialized.E05FullGramMaskingCountermodel
import PermanssonResearch.ApplicationBridge.RationalAlgebraReceipt

/-! Distinct Euclidean fixtures for the degenerate and masking boundaries.
The positive-gap receipt remains the existing positive-gap-only profile.
-/

namespace PermanssonResearch.Specialized.E05ZeroGapFixture

open scoped InnerProductSpace BigOperators
open PermanssonResearch.Specialized
open PermanssonResearch.ApplicationBridge.RationalAlgebraReceipt
set_option autoImplicit false

def xQ : Fin 2 → ℚ := ![1, 2]
def parallelQ : Fin 2 → ℚ := ![2, 4]
def zeroQ : Fin 2 → ℚ := ![0, 0]
def yQ : Fin 2 → ℚ := ![3, -1]
def wQ : Fin 2 → ℚ := ![14, -7]

noncomputable def signed (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (⟪x, gramWitness x y⟫_ℝ ^ 2 - ⟪y, gramWitness x y⟫_ℝ ^ 2)

theorem parallel_gap : gramGap (ev xQ) (ev parallelQ) = 0 := by
  unfold gramGap
  rw [norm_sq_ev, norm_sq_ev, inner_ev]
  norm_num [xQ, parallelQ, Fin.sum_univ_two]

theorem parallel_witness_zero : gramWitness (ev xQ) (ev parallelQ) = 0 :=
  gramWitness_eq_zero_of_gap_zero parallel_gap

theorem parallel_signed_zero : signed (ev xQ) (ev parallelQ) = 0 :=
  signedGram_zero_of_gap_zero 2 (ev xQ) (ev parallelQ) parallel_gap

theorem parallel_unit_norm_zero : ‖unitGramWitness (ev xQ) (ev parallelQ)‖ = 0 := by
  rw [unitGramWitness_eq_zero_of_gap_zero parallel_gap, norm_zero]

theorem parallel_unit_not_unit : ‖unitGramWitness (ev xQ) (ev parallelQ)‖ ≠ 1 :=
  unitWitness_not_unit_of_gap_zero parallel_gap

theorem zero_left_gap : gramGap (ev zeroQ) (ev yQ) = 0 := by
  unfold gramGap
  rw [norm_sq_ev, norm_sq_ev, inner_ev]
  norm_num [zeroQ, yQ, Fin.sum_univ_two]

theorem zero_left_witness : gramWitness (ev zeroQ) (ev yQ) = 0 :=
  gramWitness_eq_zero_of_gap_zero zero_left_gap

theorem zero_right_gap : gramGap (ev xQ) (ev zeroQ) = 0 := by
  unfold gramGap
  rw [norm_sq_ev, norm_sq_ev, inner_ev]
  norm_num [xQ, zeroQ, Fin.sum_univ_two]

theorem zero_right_witness : gramWitness (ev xQ) (ev zeroQ) = 0 :=
  gramWitness_eq_zero_of_gap_zero zero_right_gap

/-- Do not widen the released positive-gap checker to zero-gap inputs. -/
theorem parallel_receipt_rejected : checkGram xQ parallelQ zeroQ 2 0 0 = false := by
  unfold checkGram
  have hn : ¬ GramChecks xQ parallelQ zeroQ 2 0 0 := by
    intro h
    exact (lt_irrefl (0 : ℚ)) h.2.2.1
  simp [hn]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem positive_receipt : checkGram xQ yQ wQ 2 49 (98/5) = true := by
  decide +kernel

theorem positive_witness : gramWitness (ev xQ) (ev yQ) = ev wQ :=
  (checked_gram xQ yQ wQ 2 49 (98/5) positive_receipt).1

theorem positive_gap : gramGap (ev xQ) (ev yQ) = 49 := by
  have h := (checked_gram xQ yQ wQ 2 49 (98/5) positive_receipt).2.1
  norm_num at h
  exact h

theorem positive_gap_pos : 0 < gramGap (ev xQ) (ev yQ) := by
  rw [positive_gap]
  norm_num

theorem positive_norm_sq : ‖gramWitness (ev xQ) (ev yQ)‖ ^ 2 = 245 := by
  rw [positive_witness, norm_sq_ev]
  norm_num [wQ, Fin.sum_univ_two]

theorem positive_unit_norm : ‖unitGramWitness (ev xQ) (ev yQ)‖ = 1 :=
  norm_unitGramWitness positive_gap_pos

theorem positive_signed_value : signed (ev xQ) (ev yQ) = -4802 := by
  unfold signed
  rw [signedGram_witness_value, positive_gap]
  norm_num

/-- Actual rank-one quadratic background; nonnegative on every vector for b≥0. -/
noncomputable def background (b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  b * ⟪ev yQ, v⟫_ℝ ^ 2

theorem background_nonnegative (b : ℝ) (hb : 0 ≤ b)
    (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ background b v :=
  mul_nonneg hb (sq_nonneg _)

noncomputable def combined (b : ℝ) : ℝ :=
  signed (ev xQ) (ev yQ) + background b (gramWitness (ev xQ) (ev yQ))

theorem below_threshold : combined 1 = -2401 := by
  unfold combined background
  rw [positive_signed_value, inner_gramWitness_right, positive_gap]
  norm_num

theorem at_threshold : combined 2 = 0 := by
  unfold combined background
  rw [positive_signed_value, inner_gramWitness_right, positive_gap]
  norm_num

theorem above_threshold : combined 4 = 4802 := by
  unfold combined background
  rw [positive_signed_value, inner_gramWitness_right, positive_gap]
  norm_num

theorem background_above_value :
    background 4 (gramWitness (ev xQ) (ev yQ)) = 9604 := by
  unfold background
  rw [inner_gramWitness_right, positive_gap]
  norm_num

end PermanssonResearch.Specialized.E05ZeroGapFixture
