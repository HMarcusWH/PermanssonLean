import PermanssonResearch.ContinuousTime.FiniteWindow
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.Finset.Sort

namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set

/-- Independent continuous marks are almost surely distinct, including over
    the countable sequence from which every bounded window takes its prefix. -/
theorem ae_distinct_uniforms : ∀ᵐ u ∂uniformSequence, Function.Injective u := by
  suffices hh : ∀ i j : ℕ, i ≠ j → ∀ᵐ u ∂uniformSequence, u i ≠ u j by
    have H : ∀ᵐ u ∂uniformSequence, ∀ i j : ℕ, i ≠ j → u i ≠ u j := by
      exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall fun _ h => False.elim (h hij)
        · exact (hh i j hij).mono fun _ h _ => h
    exact H.mono fun _ h _ _ eq => by_contra fun neq => (h _ _ neq) eq
  intro i j hij
  rw [ae_iff]
  have hmap := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => uniform01) hij
  have hm : MeasurableSet (Set.diagonal ℝ) := measurableSet_diagonal
  calc
    _ = uniformSequence ((fun u => (u i, u j)) ⁻¹' Set.diagonal ℝ) := by
      congr 1; ext; simp [Set.diagonal]
    _ = (uniform01.prod uniform01) (Set.diagonal ℝ) := by
      rw [← Measure.map_apply (by fun_prop) hm]
      exact congrArg (fun m : Measure (ℝ × ℝ) => m _) hmap
    _ = 0 := by
      rw [Measure.prod_apply hm]
      simp [uniform01, Set.diagonal, Measure.restrict_apply]

/-- Every tick count between zero and N is realized at some observation time
    when the uniform marks are distinct. -/
theorem window_count_hits (n : ℕ) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Ioo 0 1)
    (hinj : Function.Injective u) {T : ℝ} (hT : 0 < T) (k : ℕ) (hk : k ≤ n) :
    ∃ s ∈ Icc 0 T, windowCount n u T s = k := by
  classical
  cases k with
  | zero =>
    refine ⟨0, ⟨le_rfl, hT.le⟩, ?_⟩
    simp [windowCount, fun i => not_le.mpr (mul_pos (hu i).1 hT)]
  | succ k =>
    let a (i : Fin n) : ℝ := u i * T
    have ha : Function.Injective a := fun i j h =>
      Fin.ext (hinj (mul_right_cancel₀ hT.ne' h))
    let S := Finset.univ.image a
    have hc : S.card = n := by simp [S, Finset.card_image_of_injective _ ha]
    let sorted := S.orderIsoOfFin hc
    let ranked : Fin n → S := fun i => ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have bij : Function.Bijective ranked := by
      constructor
      · intro i j h; exact ha (congrArg Subtype.val h)
      · intro b
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.2
        exact ⟨i, Subtype.ext hi⟩
    let perm := (Equiv.ofBijective ranked bij).trans sorted.symm.toEquiv
    let index : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
    let s : ℝ := (sorted index).val
    obtain ⟨j, hj⟩ := bij.2 (sorted index)
    have hsj : a j = s := congrArg Subtype.val hj
    have hs : s ∈ Icc 0 T := by
      rw [← hsj]
      exact ⟨(mul_pos (hu _).1 hT).le, by simpa [a] using mul_le_mul_of_nonneg_right (hu j).2.le hT.le⟩
    refine ⟨s, hs, ?_⟩
    have cond (i : Fin n) : a i ≤ s ↔ perm i ≤ index := by
      change ranked i ≤ sorted index ↔ sorted.symm (ranked i) ≤ index
      exact sorted.symm_apply_le.symm
    rw [windowCount, ← Fin.sum_univ_eq_sum_range]
    change (∑ i : Fin n, if a i ≤ s then 1 else 0) = k+1
    simp_rw [cond]
    rw [perm.sum_comp (fun i => if i ≤ index then (1 : ℕ) else 0)]
    rw [Finset.sum_boole]
    have eq : Finset.univ.filter (fun i => i ≤ index) = Finset.Iic index := by ext; simp
    rw [eq, Fin.card_Iic]
    rfl

variable {Y : Type*}

theorem window_retention_iff (n : ℕ) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Ioo 0 1)
    (hinj : Function.Injective u) (z : ℕ → Y) {T : ℝ} (hT : 0 < T) (B : Set Y) :
    (∀ s ∈ Icc 0 T, windowAt T s (n,u,z) ∈ B) ↔ ∀ k ≤ n, z k ∈ B := by
  constructor
  · intro h k hk
    obtain ⟨s, hs, he⟩ := window_count_hits n hu hinj hT k hk
    simpa [windowAt, he] using h s hs
  · intro h s _
    apply h
    unfold windowCount
    calc
      _ ≤ ∑ _ ∈ Finset.range n, 1 := Finset.sum_le_sum fun i _ => by split <;> decide
      _ = n := by simp

end PermanssonResearch.ContinuousTime
