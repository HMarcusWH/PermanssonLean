import PermanssonResearch.ContinuousTime.UniformizedSemigroup
import PermanssonResearch.ContinuousTime.ClockPathLaw

namespace PermanssonResearch.ContinuousTime

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mask both sides; keep missing row mass as loss. -/
noncomputable def killed (K : Matrix ι ι ℝ) (B : Set ι) [DecidablePred (· ∈ B)] :
    Matrix ι ι ℝ := fun i j => if i ∈ B ∧ j ∈ B then K i j else 0

def regionIndicator (B : Set ι) [DecidablePred (· ∈ B)] (i : ι) : ℝ :=
  if i ∈ B then 1 else 0

noncomputable def retained (K : Matrix ι ι ℝ) (B : Set ι) [DecidablePred (· ∈ B)]
    (x : ℝ) (i : ι) := ∑ j, transition (killed K B) x i j * regionIndicator B j

omit [DecidableEq ι] in
theorem killed_row_le {K : Matrix ι ι ℝ} (h : Stochastic K)
    (B : Set ι) [DecidablePred (· ∈ B)] (i : ι) : ∑ j, killed K B i j ≤ 1 := by
  rw [← h.row i]
  exact Finset.sum_le_sum fun j _ => by
    unfold killed
    split <;> simp_all [h.nonneg]

theorem retained_zero (K : Matrix ι ι ℝ) (B : Set ι) [DecidablePred (· ∈ B)] (i : ι) :
    retained K B 0 i = regionIndicator B i := by
  simp [retained, transition_zero, Matrix.one_apply, ite_mul]

theorem retained_series (K : Matrix ι ι ℝ) (B : Set ι) [DecidablePred (· ∈ B)]
    (x : ℝ) (i : ι) :
    HasSum (fun n => weight x n * ∑ j, ((killed K B) ^ n) i j * regionIndicator B j)
      (retained K B x i) := by
  have H := hasSum_sum (s := Finset.univ) fun j _ =>
    (entry_series (killed K B) x i j).mul_right (regionIndicator B j)
  simpa only [retained, Finset.mul_sum, mul_assoc] using H

end PermanssonResearch.ContinuousTime
