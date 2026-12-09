import PermanssonResearch.ContinuousTime.ClockNonexplosion
import PermanssonResearch.ContinuousTime.UniformizedSemigroup
import PermanssonResearch.MultipleLimit.CanonicalKernelMarginals

/-! A finite-window construction: sample a Poisson count, then independent uniform
    marks and a canonical state skeleton. Evaluation uses the order of the mark
    times. This family is not identified here with the infinite waiting-time law. -/

namespace PermanssonResearch.ContinuousTime

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable def countLaw (x : ℝ) : Measure ℕ :=
  Measure.sum fun n => ENNReal.ofReal (weight x n) • Measure.dirac n

theorem countLaw_probability {x : ℝ} (hx : 0 ≤ x) : IsProbabilityMeasure (countLaw x) :=
  (poissonWeights_sum x).isProbabilityMeasure_sum_dirac (weight_nonneg hx)

theorem countLaw_atom (x : ℝ) (n : ℕ) : countLaw x {n} = ENNReal.ofReal (weight x n) := by
  exact Measure.sum_smul_dirac_singleton

variable {Y : Type*} [MeasurableSpace Y]
abbrev WindowSample (Y : Type*) := ℕ × (ℕ → ℝ) × (ℕ → Y)

noncomputable def windowLaw (x : ℝ) (μ : Measure (ℕ → Y)) : Measure (WindowSample Y) :=
  (countLaw x).prod (uniformSequence.prod μ)

theorem window_probability {x : ℝ} (hx : 0 ≤ x) (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (windowLaw x μ) := by
  let : IsProbabilityMeasure (countLaw x) := countLaw_probability hx
  unfold windowLaw
  infer_instance

noncomputable def windowCount (n : ℕ) (u : ℕ → ℝ) (T s : ℝ) : ℕ :=
  ∑ k ∈ Finset.range n, if u k * T ≤ s then 1 else 0

noncomputable def windowAt (T s : ℝ) (w : WindowSample Y) : Y :=
  w.2.2 (windowCount w.1 w.2.1 T s)

theorem windowCount_terminal (n : ℕ) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Ioo 0 1)
    {T : ℝ} (hT : 0 < T) : windowCount n u T T = n := by
  have hh (i : ℕ) : u i * T ≤ T := by
    simpa using mul_le_mul_of_nonneg_right (hu i).2.le hT.le
  simp [windowCount, hh]

theorem measurable_windowAt (T s : ℝ) : Measurable (windowAt (Y := Y) T s) := by
  apply measurable_from_prod_countable_right
  intro n
  have hcnt : Measurable fun u : (ℕ → ℝ) => windowCount n u T s := by
    exact (Finset.range n).measurable_fun_sum fun i _ =>
      Measurable.ite (measurableSet_le ((show Measurable (fun u : ℕ → ℝ => u i) from measurable_pi_apply i).mul_const T) measurable_const)
        measurable_const measurable_const
  have hEval : Measurable (fun q : (ℕ → Y) × ℕ => q.1 q.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact hEval.comp (measurable_snd.prodMk (hcnt.comp measurable_fst))

/-- The probability of any measurable event in the entire timed sample
    disintegrates exactly over the generated count. -/
theorem window_event (x : ℝ) (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ]
    {E : Set (WindowSample Y)} (hE : MeasurableSet E) :
    windowLaw x μ E = ∑' n, ENNReal.ofReal (weight x n) *
        (uniformSequence.prod μ) (Prod.mk n ⁻¹' E) := by
  simp only [windowLaw, countLaw, Measure.prod_sum_left, Measure.sum_apply _ hE,
    Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left hE]

theorem terminal_window_law (x : ℝ) (μ : Measure (ℕ → Y)) [IsProbabilityMeasure μ]
    {T : ℝ} (hT : 0 < T) {D : Set Y} (hD : MeasurableSet D) :
    (windowLaw x μ).map (windowAt T T) D =
      ∑' n, ENNReal.ofReal (weight x n) * μ ((fun z => z n) ⁻¹' D) := by
  rw [Measure.map_apply (measurable_windowAt T T) hD, window_event x μ ((measurable_windowAt T T) hD)]
  apply tsum_congr
  intro n
  congr 1
  have hcoords : ∀ᵐ p ∂(uniformSequence.prod μ), ∀ k : ℕ, p.1 k ∈ Ioo 0 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := uniformSequence) (ν := μ)).ae positive_uniform_coordinates
  calc
    _ = (uniformSequence.prod μ) (Prod.snd ⁻¹' ((fun z => z n) ⁻¹' D)) := by
      apply measure_congr
      filter_upwards [hcoords] with p hp
      apply propext
      change p.2 (windowCount n p.1 T T) ∈ D ↔ p.2 n ∈ D
      rw [windowCount_terminal n hp hT]
    _ = _ := by
      rw [← Measure.map_apply measurable_snd ((measurable_pi_apply n) hD), Measure.map_snd_prod]
      simp

theorem canonical_window_law (r : PositiveRate) {T : ℝ} (hT : 0 < T)
    (K : Kernel Y Y) [IsMarkovKernel K] [MeasurableSingletonClass Y] (y : Y)
    {D : Set Y} (hD : MeasurableSet D) :
    (windowLaw (r.val*T) (MultipleLimit.FiniteCanonicalPath.canonicalPathLaw K (Measure.dirac y))).map
      (windowAt T T) D = ∑' n, ENNReal.ofReal (weight (r.val*T) n) * (K ^ n) y D := by
  rw [terminal_window_law _ _ hT hD]
  apply tsum_congr
  intro n
  rw [← Measure.map_apply (measurable_pi_apply n) hD,
    MultipleLimit.CanonicalKernelMarginals.canonical_eval_eq_kernel_pow]

/-- The kernel powers in the actual finite-window evaluation law are the
    matrix powers of the literal typed transition atoms. -/
theorem kernel_powers_atoms [Fintype Y] [DecidableEq Y] [MeasurableSingletonClass Y]
    (K : Kernel Y Y) [IsMarkovKernel K] (A : Matrix Y Y ℝ) (hA : Stochastic A)
    (hatom : ∀ i j, K i {j} = ENNReal.ofReal (A i j)) (n : ℕ) (i j : Y) :
    (K ^ n) i {j} = ENNReal.ofReal ((A ^ n) i j) := by
  induction n generalizing i j with
  | zero =>
    change Kernel.id i {j} = ENNReal.ofReal ((1 : Matrix Y Y ℝ) i j)
    by_cases h : i = j <;> simp [Kernel.id_apply, Matrix.one_apply, h]
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton _), lintegral_fintype,
      pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg ((hA.pow n).nonneg i k) (hA.nonneg k j))]
    apply Finset.sum_congr rfl
    intro k _
    rw [hatom, ih, ENNReal.ofReal_mul ((hA.pow n).nonneg i k), mul_comm]

theorem typed_terminal_semigroup {ns nx na : ℕ} (w : ApplicationBridge.FiniteWorldInput ns nx na)
    (r : PositiveRate) {T : ℝ} (hT : 0 < T) (y z : Fin ns × Fin nx) :
    (windowLaw (r.val*T) (MultipleLimit.FiniteCanonicalPath.canonicalPathLaw w.inducedRationalKernel
      (Measure.dirac y))).map (windowAt T T) {z} =
      ENNReal.ofReal (transition (typedMatrix w) (r.val*T) y z) := by
  have hx := mul_nonneg r.pos.le hT.le
  have hK := typed_stochastic w
  have H := entry_series (typedMatrix w) (r.val*T) y z
  rw [canonical_window_law r hT _ _ (measurableSet_singleton _), ← H.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (weight_nonneg hx n) ((hK.pow n).nonneg y z)) H.summable]
  apply tsum_congr
  intro n
  rw [kernel_powers_atoms _ _ hK w.inducedRationalKernel_singleton,
    ENNReal.ofReal_mul (weight_nonneg hx n)]

end PermanssonResearch.ContinuousTime
