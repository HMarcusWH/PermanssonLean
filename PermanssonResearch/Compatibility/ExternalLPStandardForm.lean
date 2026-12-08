import PermanssonResearch.ApplicationBridge.LinearProgramReceipt

/-! Equality-form LPs over the disjoint union of shifted and slack coordinates. -/
namespace PermanssonResearch.Compatibility.ExternalLPStandardForm
open PermanssonResearch.ApplicationBridge.LinearProgramReceipt

variable {m n : ℕ}
abbrev Col (n m : ℕ) := Fin n ⊕ Fin m

def B (A : Fin m → Fin n → ℚ) (i : Fin m) : Col n m → ℚ
  | .inl j => A i j
  | .inr k => if i = k then 1 else 0

def cost (c : Fin n → ℚ) : Col n m → ℚ := Sum.elim (fun j => -c j) (fun _ => 0)
def join (z : Fin n → ℚ) (s : Fin m → ℚ) : Col n m → ℚ := Sum.elim z s

def feasible (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (w : Col n m → ℚ) :=
  (∀ k, 0 ≤ w k) ∧ ∀ i, (∑ k, B A i k * w k) = b i

def slack (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (z : Fin n → ℚ) (i : Fin m) :=
  b i - ∑ j, A i j * z j

theorem row_value (A : Fin m → Fin n → ℚ) (w : Col n m → ℚ) (i : Fin m) :
    (∑ k, B A i k * w k) = (∑ j, A i j * w (.inl j)) + w (.inr i) := by
  classical
  simp [Fintype.sum_sum_type, B, ite_mul]

theorem feasible_iff (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (w : Col n m → ℚ) :
    feasible A b w ↔ primalFeasible A b (fun j => w (.inl j)) ∧
      (∀ i, w (.inr i) = slack A b (fun j => w (.inl j)) i) := by
  constructor
  · rintro ⟨hn, he⟩
    simp only [row_value] at he
    refine ⟨⟨fun j => hn (.inl j), fun i => ?_⟩, fun i => ?_⟩
    · linarith [he i, hn (.inr i)]
    · unfold slack
      linarith [he i]
  · rintro ⟨⟨hz, hr⟩, hs⟩
    constructor
    · intro k
      cases k with
      | inl j => exact hz j
      | inr i => rw [hs i]; exact sub_nonneg.mpr (hr i)
    · intro i
      rw [row_value, hs i]
      simp [slack]

theorem unique_slack (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ) (z : Fin n → ℚ)
    (hz : primalFeasible A b z) : ∃! s, feasible A b (join z s) := by
  refine ⟨slack A b z, (feasible_iff ..).2 ⟨hz, fun _ => rfl⟩, ?_⟩
  intro s hs
  exact funext ((feasible_iff ..).1 hs).2

theorem dual_iff (A : Fin m → Fin n → ℚ) (c : Fin n → ℚ) (q : Fin m → ℚ) :
    (∀ k : Col n m, (∑ i, q i * B A i k) ≤ cost c k) ↔ dualFeasible A c (fun i => -q i) := by
  classical
  constructor
  · intro h
    constructor
    · intro i
      have hs := h (.inr i)
      simpa [B, cost, mul_ite] using hs
    · intro j
      have hs := h (.inl j)
      simpa [B, cost, neg_mul, Finset.sum_neg_distrib] using (neg_le_neg hs)
  · rintro ⟨hs, hc⟩ (j | i)
    · simpa [B, cost, neg_mul, Finset.sum_neg_distrib] using (neg_le_neg (hc j))
    · simpa [B, cost, mul_ite] using hs i

theorem farkas_iff (A : Fin m → Fin n → ℚ) (r : Fin m → ℚ) :
    (∀ k : Col n m, 0 ≤ ∑ i, r i * B A i k) ↔
      (∀ i, 0 ≤ r i) ∧ (∀ j, 0 ≤ ∑ i, r i * A i j) := by
  classical
  constructor
  · intro h
    exact ⟨fun i => by simpa [B, mul_ite] using h (.inr i), fun j => h (.inl j)⟩
  · rintro ⟨hs, hc⟩ (j | i)
    · exact hc j
    · simpa [B, mul_ite] using hs i

theorem cost_value (c : Fin n → ℚ) (w : Col n m → ℚ) :
    (∑ k, cost c k * w k) = -objective c (fun j => w (.inl j)) := by
  simp [cost, objective, Fintype.sum_sum_type, Finset.sum_neg_distrib]

theorem gap_iff (b q : Fin m → ℚ) (c : Fin n → ℚ) (w : Col n m → ℚ) :
    ((∑ k, cost c k * w k) = dualBound b q) ↔
      objective c (fun j => w (.inl j)) = dualBound b (fun i => -q i) := by
  rw [cost_value]
  simp only [dualBound, neg_mul, Finset.sum_neg_distrib]
  constructor <;> intro h <;> simpa using congrArg Neg.neg h

theorem reflect_optimum (A : Fin m → Fin n → ℚ) (b q : Fin m → ℚ) (c : Fin n → ℚ)
    (w : Col n m → ℚ) (hw : feasible A b w)
    (hq : ∀ k, (∑ i, q i * B A i k) ≤ cost c k)
    (hg : (∑ k, cost c k * w k) = dualBound b q) :
    ∀ z, primalFeasible A b z → objective c z ≤ objective c (fun j => w (.inl j)) := by
  apply optimum_of_matching_certificate A b c _ (fun i => -q i) ((feasible_iff ..).1 hw).1
    ((dual_iff ..).1 hq)
  exact (gap_iff ..).1 hg

theorem reflect_optimum_over_reals (A : Fin m → Fin n → ℚ) (b q : Fin m → ℚ)
    (c : Fin n → ℚ) (w : Col n m → ℚ) (hw : feasible A b w)
    (hq : ∀ k, (∑ i, q i * B A i k) ≤ cost c k)
    (hg : (∑ k, cost c k * w k) = dualBound b q) :
    ∀ z : Fin n → ℝ, (∀ j, 0 ≤ z j) →
      (∀ i, (∑ j, (A i j : ℝ) * z j) ≤ b i) →
      (∑ j, (c j : ℝ) * z j) ≤ ∑ j, (c j : ℝ) * (w (.inl j) : ℝ) :=
  optimum_over_reals A b c _ (fun i => -q i) ((feasible_iff ..).1 hw).1
    ((dual_iff ..).1 hq) ((gap_iff ..).1 hg)

theorem reflect_infeasible (A : Fin m → Fin n → ℚ) (b r : Fin m → ℚ)
    (hr : ∀ k, 0 ≤ ∑ i, r i * B A i k) (hb : dualBound b r < 0) :
    ¬ ∃ z, primalFeasible A b z := by
  obtain ⟨h0, ha⟩ := (farkas_iff ..).1 hr
  exact infeasible_of_farkas A b r h0 ha hb

theorem original_coordinates (c lo z : Fin n → ℚ) :
    objective c (fun j => z j + lo j) = objective c z + objective c lo := by
  simp [objective, mul_add, Finset.sum_add_distrib]

/-- Each original row survives the affine shift, including both halves of an equality. -/
theorem shifted_row (a x lo : Fin n → ℚ) :
    objective a (fun j => x j - lo j) = objective a x - objective a lo := by
  simp [objective, mul_sub, Finset.sum_sub_distrib]

theorem row_relations_iff (a x lo : Fin n → ℚ) (rhs : ℚ) :
    ((objective a (fun j => x j - lo j) ≤ rhs - objective a lo) ↔ objective a x ≤ rhs) ∧
    ((rhs - objective a lo ≤ objective a (fun j => x j - lo j)) ↔ rhs ≤ objective a x) ∧
    ((objective a (fun j => x j - lo j) = rhs - objective a lo) ↔ objective a x = rhs) := by
  rw [shifted_row]
  simp

theorem shift_bounds_iff (lo hi x : ℚ) :
    (0 ≤ x - lo ∧ x - lo ≤ hi - lo) ↔ (lo ≤ x ∧ x ≤ hi) := by
  simp

theorem inverse_shift (lo x : Fin n → ℚ) : (fun j => (x j - lo j) + lo j) = x := by
  funext j
  ring

theorem original_value (sign offset foreignMin : ℚ) (c : Fin n → ℚ) (w : Col n m → ℚ)
    (hf : (∑ k, cost c k * w k) = foreignMin) :
    sign * (objective c (fun j => w (.inl j)) + offset) = sign * (offset - foreignMin) := by
  rw [cost_value] at hf
  rw [← hf]
  ring

end PermanssonResearch.Compatibility.ExternalLPStandardForm
