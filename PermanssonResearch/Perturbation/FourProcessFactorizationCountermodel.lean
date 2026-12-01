import PermanssonResearch.Perturbation.FourProcessFactorizationModel
import PermanssonResearch.RegimeExit.OccupationPrefixDeletion
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Actual infinite-path occupation values under the frozen property and
comparison-set definitions. The fourth process has distinct absorbing laws.
The property is not defined by the claimed output or by a selected stationary
surrogate. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal ProbabilityTheory
namespace PermanssonResearch.Perturbation.FourProcessFactorization
open PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.StrategicWorld
open FiniteOccupationProperty
set_option autoImplicit false
noncomputable section

def descriptor (y : Y) : Bit := y.2
def score : Bit → ℝ
  | .zero => 0
  | .one => 1

def scoreContinuous : C(Bit,ℝ) := ⟨score,continuous_of_discreteTopology⟩
def Φ (ν : Measure Bit) : ℝ := ∫ b, score b ∂ν
def Φc : C(ProbabilityMeasure Bit,ℝ) :=
  ⟨fun ν => Φ ν.toMeasure,
    ProbabilityMeasure.continuous_integral_continuousMap scoreContinuous⟩

def fallback : ProbabilityMeasure Bit := diracProba .zero
def ψ : RegimePropertyMap Y ℝ := property descriptor fallback Φc

/-- Frozen specification, not a claim that every treated process is a GR. -/
def spec : RegimeSpecification Y Bit where
  region := Set.univ
  region_measurable := MeasurableSet.univ
  basin := Set.univ
  basin_measurable := MeasurableSet.univ
  basin_subset_region := subset_rfl
  descriptor := descriptor
  descriptor_measurable := measurable_snd
  target := fallback
  convergenceMode := ConvergenceMode.almostSureWeak Y Bit

def comparisonStates : Set Y := {z0,z1}

theorem comparison_pathLaw_nontrivial (p : Bool) :
    (model p false).pathLaw (Measure.dirac z0) ≠
      (model p false).pathLaw (Measure.dirac z1) := by
  intro hh
  have h := congrArg (fun μ : Measure (ℕ → Y) => μ.map (fun w => w 0)) hh
  rw [StrategicWorldModel.pathLaw_eval_zero,StrategicWorldModel.pathLaw_eval_zero] at h
  have hm := congrArg (fun μ : Measure Y => μ {z0}) h
  simp [z0,z1,Measure.dirac_apply'] at hm

def comparison (p : Bool) : ConstitutiveComparisonSet (model p false) spec where
  states := comparisonStates
  states_measurable := MeasurableSet.of_discrete
  states_subset_basin := by intro y hy; exact Set.mem_univ y
  pathLawNontrivial := ⟨z0,by simp [comparisonStates],z1,by simp [comparisonStates],
    comparison_pathLaw_nontrivial p⟩

theorem comparison_sets_eq : (comparison true).states = (comparison false).states := rfl

theorem descriptorEmpirical_eq_spec (w : ℕ → Y) (n : ℕ) :
    descriptorEmpirical descriptor n w = empiricalOccupation spec w (n+1) (Nat.succ_pos n) := rfl

/-- Weak convergence of the actual descriptor empirical laws on the Dirac
orbit. The first two observations are not erased from the finite averages. -/
theorem orbit_occupation (p a : Bool) (y : Y) :
    Tendsto (fun n => descriptorEmpirical descriptor n (detOrbit (step p a) y))
      atTop (𝓝 (diracProba (descriptor (terminal p a y)))) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun n => ∫ b, f b ∂(descriptorEmpirical descriptor n
    (detOrbit (step p a) y)).toMeasure) atTop
      (𝓝 (∫ b, f b ∂Measure.dirac (descriptor (terminal p a y))))
  rw [integral_dirac]
  let g : ℕ → ℝ := fun n => f (descriptor (detOrbit (step p a) y n))
  have heq : g =ᶠ[atTop] (fun _ : ℕ => f (descriptor (terminal p a y))) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    rw [hk]
    simp only [g,orbit_tail]
  have hpoint : Tendsto g atTop (𝓝 (f (descriptor (terminal p a y)))) :=
    tendsto_const_nhds.congr' heq.symm
  have hidx : Tendsto (fun n : ℕ => n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro t
    filter_upwards [eventually_ge_atTop t] with n hn
    omega
  have havg := hpoint.cesaro.comp hidx
  refine havg.congr fun n => ?_
  rw [descriptorEmpirical_eq_spec,RegimeExit.integral_empiricalOccupation_eq_average
    spec _ (n+1) _ f.continuous.measurable] <;> rfl

theorem actual_occupation_limits (p a : Bool) (y : Y) :
    ∀ᵐ w ∂(model p a).pathLaw (Measure.dirac y),
      Tendsto (fun n => descriptorEmpirical descriptor n w) atTop
        (𝓝 (diracProba (descriptor (terminal p a y)))) := by
  rw [actual_pathLaw,ae_dirac_eq]
  simpa using orbit_occupation p a y

theorem Φ_dirac (b : Bit) : Φ (Measure.dirac b) = score b := by
  rw [Φ,integral_dirac' _ _ (measurable_of_finite score).stronglyMeasurable]

theorem actual_property_value (p a : Bool) (y : Y) :
    baselinePropertyValue ψ (model p a) y = score (descriptor (terminal p a y)) := by
  change (∫ w, Φc (occupationLimit descriptor fallback w)
    ∂(model p a).pathLaw (Measure.dirac y)) = _
  rw [actual_pathLaw,integral_dirac' _ _
    (property_integrand_stronglyMeasurable descriptor fallback Φc)]
  rw [occupationLimit_of_tendsto descriptor fallback _ _ (orbit_occupation p a y)]
  exact Φ_dirac _

theorem baseline_value (p : Bool) (y : Y) :
    baselinePropertyValue ψ (model p false) y = 0 := by
  rw [actual_property_value] <;> rfl

theorem original_treated_value (y : Y) :
    intervenedPropertyValue ψ (J false).intervention y = 1 := by
  change baselinePropertyValue ψ (J false).intervention.apply y = 1
  rw [intervention_applied,actual_property_value] <;> rfl

theorem perturbed_treated_value (y : Y) :
    intervenedPropertyValue ψ (J true).intervention y = score (phaseBit y.1) := by
  change baselinePropertyValue ψ (J true).intervention.apply y = _
  rw [intervention_applied,actual_property_value] <;> rfl

theorem perturbed_treated_low :
    intervenedPropertyValue ψ (J true).intervention z0 = 0 := by
  rw [perturbed_treated_value] <;> rfl

theorem perturbed_treated_high :
    intervenedPropertyValue ψ (J true).intervention z1 = 1 := by
  rw [perturbed_treated_value] <;> rfl

theorem stationary_output (y : Y) :
    Φ ((Measure.dirac y).map descriptor) = score (descriptor y) := by
  rw [Measure.map_dirac' (measurable_of_finite descriptor),Φ_dirac]

theorem three_actual_factorizations (y : Y) :
    baselinePropertyValue ψ (model false false) y = Φ ((Measure.dirac z0).map descriptor) ∧
    intervenedPropertyValue ψ (J false).intervention y = Φ ((Measure.dirac z1).map descriptor) ∧
    baselinePropertyValue ψ (model true false) y = Φ ((Measure.dirac z0).map descriptor) := by
  rw [baseline_value,original_treated_value,baseline_value,stationary_output,stationary_output]
  exact ⟨rfl,rfl,rfl⟩

theorem fourth_stationary_not_actual :
    intervenedPropertyValue ψ (J true).intervention z0 ≠ Φ ((Measure.dirac z1).map descriptor) := by
  rw [perturbed_treated_low,stationary_output]
  norm_num [score,descriptor,z1]

theorem not_fourth_factorization :
    ¬ ∀ y ∈ comparisonStates,
      intervenedPropertyValue ψ (J true).intervention y = Φ ((Measure.dirac z1).map descriptor) := by
  intro h
  exact fourth_stationary_not_actual (h z0 (by simp [comparisonStates]))

/-- Stronger than rejecting a particular stationary surrogate: no constant
output, and hence no single fixed measure, can factor the fourth property. -/
theorem no_common_fourth_factorization :
    ¬ ∃ ν : Measure Y, ∀ y ∈ comparisonStates,
      intervenedPropertyValue ψ (J true).intervention y = Φ (ν.map descriptor) := by
  rintro ⟨ν,h⟩
  have h0 := h z0 (by simp [comparisonStates])
  have h1 := h z1 (by simp [comparisonStates])
  rw [perturbed_treated_low] at h0
  rw [perturbed_treated_high] at h1
  linarith

theorem original_effect (y : Y) :
    constitutiveEffect (model false false) ψ (J false) y = 1 := by
  rw [constitutiveEffect,baseline_value,original_treated_value]
  norm_num [Real.dist_eq]

theorem perturbed_effect_low :
    constitutiveEffect (model true false) ψ (J true) z0 = 0 := by
  rw [constitutiveEffect,baseline_value,perturbed_treated_low,dist_self]

theorem original_margin_eq_one :
    constitutiveMargin (model false false) spec (family false) ψ
      (comparison false) (J false) = 1 := by
  apply le_antisymm
  · have h := constitutiveMargin_le_effect (model false false) spec (family false) ψ
      (comparison false) (J false) (y := z0) (by simp [comparison,comparisonStates])
    simpa only [original_effect] using h
  · unfold constitutiveMargin
    apply le_csInf
    · exact ⟨1,z0,by simp [comparison,comparisonStates],original_effect z0⟩
    · rintro _ ⟨y,hy,rfl⟩
      rw [original_effect]

theorem perturbed_margin_eq_zero :
    constitutiveMargin (model true false) spec (family true) ψ
      (comparison true) (J true) = 0 := by
  apply le_antisymm
  · have h := constitutiveMargin_le_effect (model true false) spec (family true) ψ
      (comparison true) (J true) (y := z0) (by simp [comparison,comparisonStates])
    simpa only [perturbed_effect_low] using h
  · exact constitutiveMargin_nonneg _ _ _ _ _ _

end
end PermanssonResearch.Perturbation.FourProcessFactorization
