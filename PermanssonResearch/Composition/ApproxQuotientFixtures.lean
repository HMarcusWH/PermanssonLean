import PermanssonResearch.Composition.ApproxQuotientBinding
import PermanssonResearch.Composition.CoarseCQ1Fixtures

/-! Neutral nonzero-defect fixture: the fine subject remains the exact
six-state predecessor, but the explicitly supplied coarse baseline differs.
The separate four-state fixture below varies rows inside a fine fiber. -/
namespace PermanssonResearch.Composition.ApproxQuotientFixture
open PermanssonResearch.Composition
open PermanssonResearch.Composition.QuotientFixture
open PermanssonResearch.Composition.CoarseCQ1Fixture
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt
open PermanssonResearch.ApplicationBridge.QuotientReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def changedCoarse : FiniteWorldInput 1 3 2 :=
  mixThree (9/10) (by norm_num) (by norm_num)

theorem original_defect_checked :
    checkApproxRole (inducedMatrix source0) (inducedMatrix changedCoarse)
      sixQuotient.projection (1/10) = true := by decide +kernel

theorem original_zero_defect_rejected :
    checkApproxRole (inducedMatrix source0) (inducedMatrix changedCoarse)
      sixQuotient.projection 0 = false := by decide +kernel

theorem original_small_defect_rejected :
    checkApproxRole (inducedMatrix source0) (inducedMatrix changedCoarse)
      sixQuotient.projection (1/20) = false := by decide +kernel

theorem original_typed_prefix_budget (y : Fin 6) :
    |boundPrefixValue (inducedMatrix source0)
      (liftRegion sixQuotient.projection ({0,1} : Finset (Fin 3))) 2 y -
      boundPrefixValue (inducedMatrix changedCoarse) {0,1} 2
        (sixQuotient.projection y)| ≤ (env (1/10) 2 : ℝ) :=
  checked_projected_property_bound _ _ _ _ original_defect_checked _ _ _

theorem original_envelope : env (1/10) 2 = (19/100 : ℚ) := by decide +kernel


/-- Actual nonlumpable fine source: two states with the same coarse label
have distinct projected next-state rows. The model uses the canonical
finite rational strategic-world realization; no projected Markov law is assumed. -/
def nonLumpableFine : RationalMarkovMatrix 4 where
  entry := fun i j =>
    if i = 0 then (if j = 0 then 9/10 else if j = 1 then 1/10 else 0)
    else if i = 2 then (if j = 2 then 4/5 else if j = 3 then 1/5 else 0)
    else if i = j then 1 else 0
  entry_nonneg := by decide +kernel
  row_sum_one := by decide +kernel

def nonLumpableCoarse : RationalMarkovMatrix 2 where
  entry := fun i j =>
    if i = 0 then (if j = 0 then 9/10 else 1/10)
    else if j = 1 then 1 else 0
  entry_nonneg := by decide +kernel
  row_sum_one := by decide +kernel

def twoFiberMap (i : Fin 4) : Fin 2 := if i = 0 ∨ i = 2 then 0 else 1

theorem nonlumpable_checked :
    checkApproxRole nonLumpableFine nonLumpableCoarse twoFiberMap (1/10) = true := by
  decide +kernel

theorem nonlumpable_not_exact :
    ¬ Lumpable nonLumpableFine nonLumpableCoarse twoFiberMap := by decide +kernel

theorem nonlumpable_wrong_zero :
    checkApproxRole nonLumpableFine nonLumpableCoarse twoFiberMap 0 = false := by
  decide +kernel

theorem nonlumpable_second_row :
    projectedRowTV nonLumpableFine nonLumpableCoarse twoFiberMap 2 = (1/10 : ℚ) := by
  decide +kernel

theorem nonlumpable_actual_prefix (y : Fin 4) :
    |boundPrefixValue nonLumpableFine (liftRegion twoFiberMap {0}) 2 y -
      boundPrefixValue nonLumpableCoarse {0} 2 (twoFiberMap y)| ≤ (env (1/10) 2 : ℝ) :=
  checked_projected_property_bound _ _ _ _ nonlumpable_checked _ _ _

theorem nonlumpable_exact_values :
    PermanssonResearch.ApplicationBridge.FiniteScoreReceipt.survival nonLumpableFine
      (liftRegion twoFiberMap {0}) 2 2 = (16/25 : ℚ) ∧
    PermanssonResearch.ApplicationBridge.FiniteScoreReceipt.survival nonLumpableCoarse
      {0} 2 0 = (81/100 : ℚ) := by decide +kernel

end PermanssonResearch.Composition.ApproxQuotientFixture
