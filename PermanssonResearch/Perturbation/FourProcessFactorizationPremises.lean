import PermanssonResearch.Perturbation.FourProcessFactorizationCountermodel
import PermanssonResearch.Perturbation.DirectDualContraction
import PermanssonResearch.Perturbation.RegenerativeOccupationFactorization

/-! Retained premises of the original conditional occupationMargin_robust
interface. Only original kernels contract. A stationary fourth law is not
an actual universal fourth occupation factor. Neither the existing numerical
robustness bound nor the generated regenerative theorem is contradicted. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory
namespace PermanssonResearch.Perturbation.FourProcessFactorization
open PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.Probability
set_option autoImplicit false
noncomputable section
attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov

theorem fixed_stationary (p a : Bool) (y : Y) (hy : step p a y = y) :
    (model p a).inducedKernel ∘ₘ Measure.dirac y = Measure.dirac y := by
  ext E hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable _),
    lintegral_dirac' _ (Kernel.measurable_coe _ hE),actual_four_process_rows,hy]

theorem baseline_stationary (p : Bool) :
    (model p false).inducedKernel ∘ₘ Measure.dirac z0 = Measure.dirac z0 :=
  fixed_stationary p false z0 rfl

theorem treated_stationary (p : Bool) :
    (model p true).inducedKernel ∘ₘ Measure.dirac z1 = Measure.dirac z1 := by
  apply fixed_stationary
  cases p <;> rfl

theorem fourth_low_stationary :
    (model true true).inducedKernel ∘ₘ Measure.dirac z0 = Measure.dirac z0 :=
  fixed_stationary true true z0 rfl

theorem stationary_targets_distinct :
    (diracProba z0 : ProbabilityMeasure Y) ≠ diracProba z1 := by
  intro h
  have hm := congrArg (fun ν : ProbabilityMeasure Y => ν.toMeasure {z0}) h
  change (Measure.dirac z0 : Measure Y) {z0} = (Measure.dirac z1 : Measure Y) {z0} at hm
  simp [Measure.dirac_apply',z0,z1] at hm

theorem fourth_not_unique_stationary :
    ¬ ∃! ν : ProbabilityMeasure Y, Kernel.Invariant (model true true).inducedKernel ν.toMeasure := by
  rintro ⟨ν,_,hu⟩
  have h0 := hu (diracProba z0) fourth_low_stationary
  have h1 := hu (diracProba z1) (treated_stationary true)
  exact stationary_targets_distinct (h0.trans h1.symm)

theorem original_baseline_contraction :
    IsW1Contraction (model false false).inducedKernel 0 := by
  apply isW1Contraction_of_test_images _ le_rfl
  intro f hf y z
  rw [actual_four_process_rows,actual_four_process_rows]
  simp [step]

theorem original_treatment_contraction :
    IsW1Contraction (model false true).inducedKernel (1/2 : ℝ) := by
  apply isW1Contraction_of_test_images _ (by norm_num)
  intro f hf y z
  rw [actual_four_process_rows,actual_four_process_rows,
    integral_dirac' _ _ hf.measurable.stronglyMeasurable,
    integral_dirac' _ _ hf.measurable.stronglyMeasurable]
  have hl := hf.lipschitz.dist_le_mul (step false true y) (step false true z)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hl
  exact hl.trans (original_treatment_step_lipschitz y z)

theorem baseline_defect (y : Y) :
    W1DualLE ((model false false).inducedKernel y) ((model true false).inducedKernel y) 0 := by
  rw [baseline_kernel_eq]
  exact W1DualLE.refl _

theorem treatment_defect_bound (y : Y) :
    W1DualLE ((model false true).inducedKernel y) ((model true true).inducedKernel y) 2 := by
  intro f hf
  rw [actual_four_process_rows,actual_four_process_rows,
    integral_dirac' _ _ hf.measurable.stronglyMeasurable,
    integral_dirac' _ _ hf.measurable.stronglyMeasurable]
  have hl := hf.lipschitz.dist_le_mul (step false true y) (step true true y)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hl
  exact hl.trans (treatment_step_defect y)

theorem descriptor_lipschitz : LipschitzWith 1 descriptor := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  change dist y.2 z.2 ≤ (1 : ℝ) * dist y z
  rw [one_mul,Prod.dist_eq]
  exact le_max_right _ _

theorem score_kr : IsKRTest score := by
  refine ⟨measurable_of_finite _,?_,⟨1,?_⟩⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    cases x <;> cases y <;> norm_num [score,Real.dist_eq,bit_dist]
  · intro x
    cases x <;> norm_num [score]

theorem functional_lipschitz : IsW1LipschitzFunctional Φ 1 := by
  intro μ ν hμ hν c hc
  simpa [Φ,Real.dist_eq] using hc score score_kr

/-- Actual invariant probabilities and complete original contraction/defect
premises, with the selected fourth stationary law concentrated at z1. -/
def D0 : ContractivePerturbation (model false false).inducedKernel
    (model true false).inducedKernel where
  π := Measure.dirac z0
  πt := Measure.dirac z0
  π_isProb := inferInstance
  πt_isProb := inferInstance
  invariant := baseline_stationary false
  invariant_t := baseline_stationary true
  ρ := 0
  δ := 0
  ρ_nonneg := le_rfl
  ρ_lt_one := zero_lt_one
  contraction := original_baseline_contraction
  defect := baseline_defect
  finite := ⟨0,W1DualLE.refl _⟩

def DJ_model : ContractivePerturbation (model false true).inducedKernel
    (model true true).inducedKernel where
  π := Measure.dirac z1
  πt := Measure.dirac z1
  π_isProb := inferInstance
  πt_isProb := inferInstance
  invariant := treated_stationary false
  invariant_t := treated_stationary true
  ρ := 1/2
  δ := 2
  ρ_nonneg := by norm_num
  ρ_lt_one := by norm_num
  contraction := original_treatment_contraction
  defect := treatment_defect_bound
  finite := ⟨0,W1DualLE.refl _⟩

def DJ : ContractivePerturbation (J false).intervention.apply.inducedKernel
    (J true).intervention.apply.inducedKernel := by
  rw [intervention_applied,intervention_applied]
  exact DJ_model

theorem DJ_targets :
    DJ.π = Measure.dirac z1 ∧ DJ.πt = Measure.dirac z1 := by
  change DJ_model.π = _ ∧ DJ_model.πt = _
  exact ⟨rfl,rfl⟩

theorem no_fourth_strict_contraction :
    ¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsW1Contraction (model true true).inducedKernel ρ := by
  rintro ⟨ρ,h0,h1,hK⟩
  exact fourth_not_unique_stationary
    (FiniteInvariantConstructor.exists_unique_invariant (model true true).inducedKernel h0 h1 hK)

theorem no_fourth_regenerative_data :
    ¬ Nonempty (RegenerativeFactorization.Data (model true true).inducedKernel) := by
  rintro ⟨D⟩
  have hpositive : ENNReal.ofReal (1-D.r) ≠ 0 := by
    intro hz
    have hh := ENNReal.ofReal_eq_zero.mp hz
    linarith [D.r_lt_one]
  have hseed (y : Y) (E : Set Y) (hE : MeasurableSet E)
      (hz : (model true true).inducedKernel y E = 0) : D.seed.toMeasure E = 0 := by
    have hm := congrArg (fun μ : Measure Y => μ E) (D.mixture y)
    change (model true true).inducedKernel y E =
      (ENNReal.ofReal (1-D.r) • D.seed.toMeasure + ENNReal.ofReal D.r • D.residual y) E at hm
    simp only [hz,Measure.add_apply,Measure.smul_apply,smul_eq_mul] at hm
    have hprod := (add_eq_zero.mp hm.symm).1
    exact (mul_eq_zero.mp hprod).resolve_left hpositive
  have h0 : D.seed.toMeasure {z0} = 0 := by
    apply hseed z1 _ (measurableSet_singleton z0)
    rw [actual_four_process_rows]
    simp [step,z0,z1,phaseBit,Measure.dirac_apply']
  have hc : D.seed.toMeasure ({z0} : Set Y)ᶜ = 0 := by
    apply hseed z0 _ (measurableSet_singleton z0).compl
    rw [actual_four_process_rows]
    simp [step,z0,phaseBit,Measure.dirac_apply']
  have hh := prob_compl_eq_one_sub (μ := D.seed.toMeasure) (measurableSet_singleton z0)
  rw [h0,hc,tsub_zero] at hh
  exact zero_ne_one hh

/-- Every remaining field of the conditional interface is witnessed by
D0, DJ, spec, comparison, and the actual functional. Only the fourth
factorization conjunct fails. This is NOT a violated numerical bound. -/
theorem weakened_premises_hold :
    (comparison true).states = (comparison false).states ∧
    Measurable descriptor ∧ LipschitzWith 1 descriptor ∧
    IsW1LipschitzFunctional Φ 1 ∧
    (∀ y ∈ (comparison false).states,
      baselinePropertyValue ψ (model false false) y = Φ (D0.π.map descriptor) ∧
      intervenedPropertyValue ψ (J false).intervention y = Φ (DJ.π.map descriptor) ∧
      baselinePropertyValue ψ (model true false) y = Φ (D0.πt.map descriptor)) ∧
    ¬ (∀ y ∈ (comparison false).states,
      intervenedPropertyValue ψ (J true).intervention y = Φ (DJ.πt.map descriptor)) := by
  refine ⟨comparison_sets_eq,measurable_of_finite _,descriptor_lipschitz,
    functional_lipschitz,?_,?_⟩
  · intro y hy
    rw [DJ_targets.1]
    exact three_actual_factorizations y
  · rw [DJ_targets.2]
    exact not_fourth_factorization

theorem margin_difference_eq_one :
    |constitutiveMargin (model true false) spec (family true) ψ (comparison true) (J true) -
      constitutiveMargin (model false false) spec (family false) ψ (comparison false) (J false)| = 1 := by
  rw [original_margin_eq_one,perturbed_margin_eq_zero]
  norm_num

end
end PermanssonResearch.Perturbation.FourProcessFactorization
