import PermanssonResearch.Composition.ApproxQuotientBinding
import PermanssonResearch.Composition.CoarseCQ1Fixtures

/-! Neutral nonzero-defect fixture: the fine subject remains the exact
six-state predecessor, but the explicitly supplied coarse baseline differs.
A later fixture must also vary rows inside a fine fiber. -/
namespace PermanssonResearch.Composition.ApproxQuotientFixture
open PermanssonResearch.Composition
open PermanssonResearch.Composition.QuotientFixture
open PermanssonResearch.Composition.CoarseCQ1Fixture
open PermanssonResearch.ApplicationBridge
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

end PermanssonResearch.Composition.ApproxQuotientFixture
