import PermanssonResearch.Nontriviality.PersistentRichness
import Mathlib.MeasureTheory.Measure.DiracProba

/-! A stationary mixture of two absorbing paths has a rich mean law. Each
realized limit is instead a point mass. -/
namespace PermanssonResearch.Nontriviality.Countermodels
open MeasureTheory
open scoped ENNReal

noncomputable def absorbingMean : ProbabilityMeasure ℝ := by
  let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1
  refine ⟨μ, ⟨?_⟩⟩
  simpa [μ] using ENNReal.inv_two_add_inv_two

theorem absorbingMean_rich :
    PersistentDescriptorRichness absorbingMean ({0} : Set ℝ) {1} 1 (2 : ℝ≥0∞)⁻¹ := by
  refine ⟨measurableSet_singleton _, measurableSet_singleton _, by norm_num, by simp, ?_, ?_, ?_⟩
  · rintro a rfl b rfl
    norm_num [Real.dist_eq]
  · change _ ≤ (((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0:ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 : Measure ℝ)
      ({0} : Set ℝ))
    simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  · change _ ≤ (((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0:ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 : Measure ℝ)
      ({1} : Set ℝ))
    simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

theorem absorbing_path_not_rich (x : ℝ) :
    ¬ PersistentDescriptorRichness (diracProba x) ({0} : Set ℝ) {1} 1 (2 : ℝ≥0∞)⁻¹ :=
  fun h => persistent_not_dirac h x rfl

end PermanssonResearch.Nontriviality.Countermodels
