import PermanssonResearch.ApplicationBridge.FiniteWorldInput

/-! Uniformization of a finite generator, including the actual α/P/U-induced row. -/

namespace PermanssonResearch.ContinuousTime

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Stochastic (K : Matrix ι ι ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ K i j
  row : ∀ i, ∑ j, K i j = 1

structure IsGenerator (Q : Matrix ι ι ℝ) : Prop where
  offdiag : ∀ i j, i ≠ j → 0 ≤ Q i j
  row : ∀ i, ∑ j, Q i j = 0

def generator (K : Matrix ι ι ℝ) (rate : ℝ) : Matrix ι ι ℝ :=
  rate • (K - 1)

theorem generator_isGenerator {K : Matrix ι ι ℝ} (hK : Stochastic K)
    {r : ℝ} (hr : 0 ≤ r) : IsGenerator (generator K r) := by
  constructor
  · intro i j hij
    simpa [generator, Matrix.one_apply, hij] using mul_nonneg hr (hK.nonneg i j)
  · intro i
    simp [generator, ← Finset.mul_sum, Finset.sum_sub_distrib, Matrix.one_apply, hK.row]

noncomputable def embedded (Q : Matrix ι ι ℝ) (rate : ℝ) : Matrix ι ι ℝ :=
  1 + rate⁻¹ • Q

theorem embedded_stochastic {Q : Matrix ι ι ℝ} (hQ : IsGenerator Q) {r : ℝ}
    (hr : 0 < r) (dom : ∀ i, -Q i i ≤ r) : Stochastic (embedded Q r) := by
  constructor
  · intro i j
    by_cases h : i = j
    · subst j
      simp only [embedded, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [← div_eq_inv_mul]
      have hh : -1 ≤ Q i i / r := (le_div_iff₀ hr).2 (by linarith [dom i])
      linarith
    · simpa [embedded, Matrix.one_apply, h] using mul_nonneg (inv_nonneg.mpr hr.le) (hQ.offdiag i j h)
  · intro i
    simp [embedded, Finset.sum_add_distrib, Matrix.one_apply, ← Finset.mul_sum, hQ.row]

omit [Fintype ι] in
theorem generator_embedded (Q : Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r) :
    generator (embedded Q r) r = Q := by
  simp [generator, embedded, smul_smul, hr.ne']

noncomputable def typedMatrix {ns nx na : ℕ}
    (w : ApplicationBridge.FiniteWorldInput ns nx na) :
    Matrix (Fin ns × Fin nx) (Fin ns × Fin nx) ℝ := fun i j => w.inducedAtom i j

theorem typed_stochastic {ns nx na : ℕ} (w : ApplicationBridge.FiniteWorldInput ns nx na) :
    Stochastic (typedMatrix w) := by
  constructor
  · intro i j
    unfold typedMatrix
    exact_mod_cast w.inducedAtom_nonneg i j
  · intro i
    unfold typedMatrix
    exact_mod_cast w.inducedAtom_sum_one i

theorem Stochastic.one : Stochastic (1 : Matrix ι ι ℝ) := by
  constructor
  · intro i j
    simp [Matrix.one_apply]
    split <;> norm_num
  · simp [Matrix.one_apply]

omit [DecidableEq ι] in
theorem Stochastic.mul {A B : Matrix ι ι ℝ} (hA : Stochastic A) (hB : Stochastic B) :
    Stochastic (A * B) := by
  constructor
  · intro i j
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.nonneg i k) (hB.nonneg k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hB.row, hA.row]

theorem Stochastic.pow {K : Matrix ι ι ℝ} (h : Stochastic K) (n : ℕ) :
    Stochastic (K ^ n) := by
  induction n with
  | zero => simpa using (Stochastic.one (ι := ι))
  | succ n ih => simpa [pow_succ] using ih.mul h

end PermanssonResearch.ContinuousTime
