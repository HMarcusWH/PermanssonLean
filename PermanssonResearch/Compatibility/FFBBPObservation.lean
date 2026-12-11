import PermanssonResearch.Compatibility.FiniteLawCorrespondenceV2

/-! Receiving finite observation semantics, independently constructed in the
receiver's own environment. The contributing repository remains a source/type
reference until its own pinned replay is supplied. In particular, contraction
below uses one literal common channel and product bounds use product laws.
-/
namespace PermanssonResearch.Compatibility.ObservationV2

open PermanssonResearch.ActionTrace
open PermanssonResearch.ApproxEquilibrium
open scoped BigOperators

set_option autoImplicit false

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Full common-channel contraction, on the same complete finite carriers. -/
theorem common_channel_tv (p q : Row A) (channel : A → Row B) :
    rowTV (p.bind channel) (q.bind channel) ≤ rowTV p q := by
  rw [rowTV_half_l1, rowTV_half_l1]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    (∑ b, |(p.bind channel).mass b - (q.bind channel).mass b|) =
        ∑ b, |∑ a, (p.mass a - q.mass a) * (channel a).mass b| := by
      simp [Row.bind, Finset.sum_sub_distrib, sub_mul]
    _ ≤ ∑ b, ∑ a, |p.mass a - q.mass a| * (channel a).mass b := by
      apply Finset.sum_le_sum
      intro b _
      calc
        |∑ a, (p.mass a - q.mass a) * (channel a).mass b| ≤
            ∑ a, |(p.mass a - q.mass a) * (channel a).mass b| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a, |p.mass a - q.mass a| * (channel a).mass b := by
          apply Finset.sum_congr rfl
          intro a _
          rw [abs_mul, abs_of_nonneg ((channel a).nonneg b)]
    _ = ∑ a, |p.mass a - q.mass a| := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, Row.total, mul_one]

/-- The additive bound concerns the explicitly constructed independent
product. It does not concern a joint law known only through its marginals. -/
theorem independent_product_tv (p q : Row A) (r s : Row B) :
    rowTV (productRow p r) (productRow q s) ≤ rowTV p q + rowTV r s := by
  have sharp := product_rowTV_le p q r s
  have nonneg := mul_nonneg (rowTV_nonneg p q) (rowTV_nonneg r s)
  nlinarith

/-- An exact native joint-law equality is required before transporting any
observable score, including scores of a hidden event monitor. -/
theorem same_joint_same_score (p q : Row A) (agree : ∀ a, p.mass a = q.mass a)
    (readout : A → B) (score : B → ℝ) :
    (p.map readout).expect score = (q.map readout).expect score := by
  rw [Row.expect_map, Row.expect_map]
  unfold Row.expect
  apply Finset.sum_congr rfl
  intro a _
  rw [agree a]

end PermanssonResearch.Compatibility.ObservationV2
