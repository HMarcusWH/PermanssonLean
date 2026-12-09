import Mathlib.MeasureTheory.Measure.Basic

/-! Finite confidence-set inversion under a predeclared categorical design. Every row/category
count has a finite support, and its single-count mass is supplied by the sampling law.
The budget accounts for both the number of registered cells and the support of each count. -/
open MeasureTheory
open scoped ENNReal
namespace PermanssonResearch.Identification
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- Count-dependent support sizes allow different row sample sizes. The equality premise relates
the claimed masses to the actual law; it excludes dependent or adaptively selected samples
whose count laws differ. No independence of categories within a row is required. -/
theorem count_exclusion_bound (μ : Measure Ω) (n : I → ℕ)
    (count : (i : I) → Ω → Fin (n i + 1)) (mass : (i : I) → Fin (n i + 1) → ℝ≥0∞)
    (atomLaw : ∀ i k, μ {ω | count i ω = k} = mass i k) (threshold : I → ℝ≥0∞) :
    μ {ω | ∃ i, mass i (count i ω) ≤ threshold i} ≤
      ∑ i, ((n i + 1 : ℕ) : ℝ≥0∞) * threshold i := by
  classical
  let bad (i : I) (k : Fin (n i + 1)) := {ω | count i ω = k ∧ mass i k ≤ threshold i}
  have hbad (i : I) (k : Fin (n i + 1)) : μ (bad i k) ≤ threshold i := by
    by_cases hk : mass i k ≤ threshold i
    · simp [bad, hk, atomLaw]
    · simp [bad, hk]
  have cover : {ω | ∃ i, mass i (count i ω) ≤ threshold i} ⊆ ⋃ i, ⋃ k, bad i k := by
    rintro ω ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨count i ω, rfl, hi⟩⟩
  refine (measure_mono cover).trans ((measure_iUnion_fintype_le μ _).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  refine (measure_iUnion_fintype_le μ _).trans ?_
  calc ∑ k, μ (bad i k) ≤ ∑ _ : Fin (n i + 1), threshold i :=
         Finset.sum_le_sum fun k _ => hbad i k
       _ = _ := by simp [nsmul_eq_mul]

/-- The categorical marginal count mass under fixed-size IID sampling. -/
def binomialAtom (n k : ℕ) (p : ℝ≥0∞) := n.choose k * p ^ k * (1 - p) ^ (n - k)

/-- The executable count test's simultaneous exclusion probability is at most α, provided
the declared model probabilities give the actual registered marginal count laws. -/
theorem categorical_exclusion_le [Nonempty I] (μ : Measure Ω) (n : I → ℕ)
    (count : (i : I) → Ω → Fin (n i + 1)) (p : I → ℝ≥0∞) (α : ℝ≥0∞)
    (atomLaw : ∀ i (k : Fin (n i + 1)), μ {ω | count i ω = k} = binomialAtom (n i) k (p i)) :
    μ {ω | ∃ i, binomialAtom (n i) (count i ω) (p i) ≤
      α / Fintype.card I / ((n i + 1 : ℕ) : ℝ≥0∞)} ≤ α := by
  apply (count_exclusion_bound μ n count _ atomLaw _).trans
  have hc : (Fintype.card I : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have step (i : I) : ((n i + 1 : ℕ) : ℝ≥0∞) * (α / Fintype.card I / ((n i + 1 : ℕ) : ℝ≥0∞)) =
      α / Fintype.card I := ENNReal.mul_div_cancel (by exact_mod_cast Nat.succ_ne_zero (n i)) (by simp)
  simp_rw [step]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (ENNReal.mul_div_cancel hc (by simp)).le

omit [MeasurableSpace Ω] in
/-- On simultaneous coverage a true enumerated, structurally admissible candidate belongs
to the data intersection, which therefore is nonempty. Every uniform bound transfers to it. -/
theorem covered_model_bound {M S : Type*} (bank : Set M) (structural : M → Prop)
    (accept : Ω → M → Prop) (truth : M) (inBank : truth ∈ bank) (correct : structural truth)
    (ω : Ω) (covered : accept ω truth) (effect : M → S → ℝ) (L U : ℝ)
    (uniform : ∀ m ∈ bank, structural m → accept ω m → ∀ s, L ≤ effect m s ∧ effect m s ≤ U) :
    {m | m ∈ bank ∧ structural m ∧ accept ω m}.Nonempty ∧
      ∀ s, L ≤ effect truth s ∧ effect truth s ≤ U :=
  ⟨⟨truth, inBank, correct, covered⟩, uniform truth inBank correct covered⟩

end
end PermanssonResearch.Identification
