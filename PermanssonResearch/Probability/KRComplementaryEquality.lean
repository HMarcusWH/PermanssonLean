import PermanssonResearch.Probability.FirstMomentDualAttainment

/-! M-08c (conditional): actual measure-valued coupling gap and almost-everywhere
complementarity for normalized first-moment potentials. The theorem does not
assume bounded potentials or claim existence of an optimal coupling. -/

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology
namespace PermanssonResearch.Probability.FirstMomentAttainment
set_option autoImplicit false

variable {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

noncomputable def slack (f : Y → ℝ) (z : Y × Y) : ℝ :=
  dist z.1 z.2 - (f z.1 - f z.2)

theorem slack_nonneg (y0 : Y) {f : Y → ℝ}
    (hf : f ∈ normalizedPotentials y0) (z : Y × Y) : 0 ≤ slack f z :=
  sub_nonneg.mpr ((le_abs_self _).trans (hf.2 z.1 z.2))

theorem first_pullback_integrable {μ ν : Measure Y} (γ : IntegrableCoupling μ ν)
    {f : Y → ℝ} (hf : Integrable f μ) :
    Integrable (fun z : Y × Y => f z.1) γ.law := by
  have hp : MeasurePreserving Prod.fst γ.law μ := ⟨measurable_fst,γ.first⟩
  exact hp.integrable_comp_of_integrable hf

theorem second_pullback_integrable {μ ν : Measure Y} (γ : IntegrableCoupling μ ν)
    {f : Y → ℝ} (hf : Integrable f ν) :
    Integrable (fun z : Y × Y => f z.2) γ.law := by
  have hp : MeasurePreserving Prod.snd γ.law ν := ⟨measurable_snd,γ.second⟩
  exact hp.integrable_comp_of_integrable hf

theorem slack_integrable {μ ν : Measure Y} (γ : IntegrableCoupling μ ν)
    {f : Y → ℝ} (hμ : Integrable f μ) (hν : Integrable f ν) :
    Integrable (slack f) γ.law :=
  γ.cost_integrable.sub ((first_pullback_integrable γ hμ).sub
    (second_pullback_integrable γ hν))

theorem actual_coupling_gap {μ ν : Measure Y} (γ : IntegrableCoupling μ ν)
    {f : Y → ℝ} (hm : Measurable f) (hμ : Integrable f μ) (hν : Integrable f ν) :
    (∫ z, slack f z ∂γ.law) = γ.cost - signedDual μ ν f := by
  have hiμ : (∫ y, f y ∂μ) = ∫ z, f z.1 ∂γ.law := by
    calc
      _ = ∫ y, f y ∂γ.law.map Prod.fst :=
        congrArg (fun θ : Measure Y => ∫ y, f y ∂θ) γ.first.symm
      _ = _ := integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable
  have hiν : (∫ y, f y ∂ν) = ∫ z, f z.2 ∂γ.law := by
    calc
      _ = ∫ y, f y ∂γ.law.map Prod.snd :=
        congrArg (fun θ : Measure Y => ∫ y, f y ∂θ) γ.second.symm
      _ = _ := integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable
  have h1 := first_pullback_integrable γ hμ
  have h2 := second_pullback_integrable γ hν
  have hdiff : (∫ z, f z.1 - f z.2 ∂γ.law) =
      (∫ z, f z.1 ∂γ.law) - (∫ z, f z.2 ∂γ.law) := by
    simpa only [Pi.sub_apply] using (integral_sub h1 h2)
  have hslack : (∫ z, slack f z ∂γ.law) =
      (∫ z, dist z.1 z.2 ∂γ.law) - (∫ z, f z.1 - f z.2 ∂γ.law) := by
    simpa only [slack,Pi.sub_apply] using (integral_sub γ.cost_integrable (h1.sub h2))
  rw [hslack,hdiff,← hiμ,← hiν] <;> rfl

variable [SeparableSpace Y]

theorem optimal_ae_complementary (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (γ : IntegrableCoupling μ ν) (y0 : Y)
    (hμ : Integrable (fun y => dist y y0) μ) (hν : Integrable (fun y => dist y y0) ν)
    {f : Y → ℝ} (hf : f ∈ normalizedPotentials y0)
    (hp : γ.cost = couplingW1 μ ν) (hd : signedDual μ ν f = couplingW1 μ ν) :
    ∀ᵐ z ∂γ.law, f z.1 - f z.2 = dist z.1 z.2 := by
  have h1 := normalized_integrable μ y0 hμ hf
  have h2 := normalized_integrable ν y0 hν hf
  have hm := (normalized_lipschitz y0 hf).continuous.measurable
  have hgap := actual_coupling_gap γ hm h1 h2
  rw [hp,hd,sub_self] at hgap
  have hn : 0 ≤ slack f := fun z => slack_nonneg y0 hf z
  have hs := (integral_eq_zero_iff_of_nonneg hn (slack_integrable γ h1 h2)).mp hgap
  filter_upwards [hs] with z hz
  change dist z.1 z.2 - (f z.1 - f z.2) = 0 at hz
  linarith

theorem ae_complementary_certifies (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (γ : IntegrableCoupling μ ν) (y0 : Y)
    (hμ : Integrable (fun y => dist y y0) μ) (hν : Integrable (fun y => dist y y0) ν)
    {f : Y → ℝ} (hf : f ∈ normalizedPotentials y0)
    (hc : ∀ᵐ z ∂γ.law, f z.1 - f z.2 = dist z.1 z.2) :
    γ.cost = couplingW1 μ ν ∧ signedDual μ ν f = couplingW1 μ ν := by
  have h1 := normalized_integrable μ y0 hμ hf
  have h2 := normalized_integrable ν y0 hν hf
  have hm := (normalized_lipschitz y0 hf).continuous.measurable
  have hzero : (∫ z, slack f z ∂γ.law) = 0 := by
    have he : slack f =ᵐ[γ.law] 0 := by
      filter_upwards [hc] with z hz
      change dist z.1 z.2 - (f z.1 - f z.2) = 0
      rw [hz,sub_self]
    simpa using integral_congr_ae he
  have hgap := actual_coupling_gap γ hm h1 h2
  rw [hzero] at hgap
  have hp : couplingW1 μ ν ≤ γ.cost :=
    csInf_le ⟨0,by rintro x ⟨η,rfl⟩; exact η.cost_nonneg⟩ ⟨γ,rfl⟩
  have hd := firstMoment_signed_le μ ν y0 hμ hν hf
  constructor <;> linarith

/-- Dual attainment and complementary equality for every supplied genuine
optimal coupling. Existence of that coupling is the separate M-08b obligation. -/
theorem exists_potential_for_optimal_coupling (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (γ : IntegrableCoupling μ ν) (y0 : Y)
    (hμ : Integrable (fun y => dist y y0) μ) (hν : Integrable (fun y => dist y y0) ν)
    (hp : γ.cost = couplingW1 μ ν) :
    ∃ f : Y → ℝ, f ∈ normalizedPotentials y0 ∧ Integrable f μ ∧ Integrable f ν ∧
      signedDual μ ν f = couplingW1 μ ν ∧
      (∀ᵐ z ∂γ.law, f z.1 - f z.2 = dist z.1 z.2) := by
  obtain ⟨f,hf,h1,h2,hd⟩ := firstMoment_exists_optimal_potential μ ν y0 hμ hν
  exact ⟨f,hf,h1,h2,hd,optimal_ae_complementary μ ν γ y0 hμ hν hf hp hd⟩

end PermanssonResearch.Probability.FirstMomentAttainment
