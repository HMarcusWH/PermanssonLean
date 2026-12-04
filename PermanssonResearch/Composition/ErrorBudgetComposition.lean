import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! Additive metric budgets require an identical intermediate object.
The conditional product statement only combines an explicitly proved
product lower bound; it does not establish a probabilistic coupling. -/
namespace PermanssonResearch.Composition
set_option autoImplicit false

theorem metric_budget_add {X : Type*} [PseudoMetricSpace X]
    {x y z : X} {a b : ℝ} (hxy : dist x y ≤ a) (hyz : dist y z ≤ b) :
    dist x z ≤ a + b :=
  (dist_triangle x y z).trans (add_le_add hxy hyz)

theorem abs_budget_add {x y z a b : ℝ}
    (hxy : |x-y| ≤ a) (hyz : |y-z| ≤ b) :
    |x-z| ≤ a+b :=
  (abs_sub_le x y z).trans (add_le_add hxy hyz)

theorem product_deficit_budget {r s t e d : ℝ}
    (hr : 1-e ≤ r) (hs : 1-d ≤ s) (he : e ≤ 1) (hd : d ≤ 1)
    (hproduct : r*s ≤ t) :
    1-t ≤ 1-(1-e)*(1-d) := by
  have hr0 : 0 ≤ r := by linarith
  have hd0 : 0 ≤ 1-d := by linarith
  have h := mul_le_mul hr hs hd0 hr0
  linarith

end PermanssonResearch.Composition
