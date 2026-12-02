import PermanssonResearch.Probability.FiniteKantorovichDuality
import PermanssonResearch.ReverseSolver.PolytopeActive

/-! M-07 / A-01: normalized finite KR attainment and complementary equality
on the genuine measure-valued coupling. No bounded-by-one restriction. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace PermanssonResearch.Probability.FiniteKR
open ActionTrace
set_option autoImplicit false

variable {Y : Type*} [Fintype Y] [PseudoMetricSpace Y]

def normalizedPotentials (y0 : Y) : Set (Y → ℝ) :=
  {f | f y0 = 0 ∧ ∀ x y, |f x - f y| ≤ dist x y}

theorem normalized_closed (y0 : Y) : IsClosed (normalizedPotentials y0) := by
  have he : normalizedPotentials y0 =
      {f : Y → ℝ | f y0 = 0} ∩
        ⋂ x : Y, ⋂ y : Y, {f : Y → ℝ | |f x - f y| ≤ dist x y} := by
    ext f
    simp [normalizedPotentials]
  rw [he]
  exact (isClosed_eq (continuous_apply y0) continuous_const).inter
    (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le (((continuous_apply x).sub (continuous_apply y)).abs) continuous_const)

theorem normalized_compact (y0 : Y) : IsCompact (normalizedPotentials y0) := by
  apply (isCompact_Icc (a := fun y : Y => -dist y y0)
    (b := fun y : Y => dist y y0)).of_isClosed_subset (normalized_closed y0)
  intro f hf
  constructor
  · intro y
    have h := hf.2 y y0
    rw [hf.1, sub_zero] at h
    exact (abs_le.mp h).1
  · intro y
    have h := hf.2 y y0
    rw [hf.1, sub_zero] at h
    exact (abs_le.mp h).2

theorem normalized_nonempty (y0 : Y) : (normalizedPotentials y0).Nonempty := by
  refine ⟨fun _ => 0, rfl, ?_⟩
  intro x y
  simpa using (dist_nonneg : 0 ≤ dist x y)

theorem normalized_lipschitz (y0 : Y) {f : Y → ℝ}
    (hf : f ∈ normalizedPotentials y0) : LipschitzWith 1 f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using hf.2 x y

theorem normalize_mem (y0 : Y) {f : Y → ℝ} (hf : LipschitzWith 1 f) :
    (fun y => f y - f y0) ∈ normalizedPotentials y0 := by
  refine ⟨sub_self _, ?_⟩
  intro x y
  have h := hf.dist_le_mul x y
  have he : f x - f y0 - (f y - f y0) = f x - f y := by ring
  rw [he]
  simpa [Real.dist_eq] using h

theorem normalized_neg (y0 : Y) {f : Y → ℝ}
    (hf : f ∈ normalizedPotentials y0) : (fun y => -f y) ∈ normalizedPotentials y0 := by
  refine ⟨by simp [hf.1], ?_⟩
  intro x y
  change |(-f x) - (-f y)| ≤ dist x y
  have he : (-f x) - (-f y) = -(f x - f y) := by ring
  rw [he, abs_neg]
  exact hf.2 x y

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

noncomputable def signedDual (μ ν : Measure Y) (f : Y → ℝ) : ℝ :=
  (∫ y, f y ∂μ) - ∫ y, f y ∂ν

theorem signed_eq_expect (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : Y → ℝ) :
    signedDual μ ν f = (Row.ofMeasure μ).expect f - (Row.ofMeasure ν).expect f := by
  simp only [signedDual, Row.expect_eq_integral, Row.ofMeasure_measure]

theorem signed_normalize (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : Y → ℝ) (y0 : Y) :
    signedDual μ ν (fun y => f y - f y0) = signedDual μ ν f := by
  rw [signed_eq_expect, signed_eq_expect]
  simp only [Row.expect_sub, Row.expect_const] <;> ring

theorem signed_neg (μ ν : Measure Y) (f : Y → ℝ) :
    signedDual μ ν (fun y => -f y) = -signedDual μ ν f := by
  simp only [signedDual, integral_neg] <;> ring

theorem signed_continuous (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : Continuous (signedDual μ ν) := by
  have he : signedDual μ ν = fun f =>
      (∑ y, (Row.ofMeasure μ).mass y * f y) -
      (∑ y, (Row.ofMeasure ν).mass y * f y) := by
    funext f
    exact signed_eq_expect μ ν f
  rw [he]
  fun_prop

theorem finite_exists_optimal_kr_potential (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (y0 : Y) :
    ∃ f : Y → ℝ, f y0 = 0 ∧ IsKRTest f ∧ signedDual μ ν f = couplingW1 μ ν := by
  obtain ⟨f, hf, hm⟩ := (normalized_compact y0).exists_isMaxOn
    (normalized_nonempty y0) (signed_continuous μ ν).continuousOn
  letI : Nonempty Y := ⟨y0⟩
  have htest := FiniteTransport.finite_isKRTest (normalized_lipschitz y0 hf)
  refine ⟨f, hf.1, htest, le_antisymm ?_ ?_⟩
  · exact (le_abs_self _).trans (finite_w1DualLE_couplingW1 μ ν f htest)
  · apply finite_couplingW1_le_of_w1DualLE
    intro g hg
    let g0 : Y → ℝ := fun y => g y - g y0
    have hg0 : g0 ∈ normalizedPotentials y0 := normalize_mem y0 hg.lipschitz
    have hn := normalized_neg y0 hg0
    have hp : signedDual μ ν g0 ≤ signedDual μ ν f := by
      first | exact hm hg0 | exact hm g0 hg0
    have hq : signedDual μ ν (fun y => -g0 y) ≤ signedDual μ ν f := by
      first | exact hm hn | exact hm _ hn
    rw [signed_neg] at hq
    have he : signedDual μ ν g0 = signedDual μ ν g := signed_normalize μ ν g y0
    rw [he] at hp hq
    change |signedDual μ ν g| ≤ signedDual μ ν f
    exact abs_le.mpr ⟨by linarith, hp⟩

theorem slack_nonneg {f : Y → ℝ} (hf : IsKRTest f) (z : Y × Y) :
    0 ≤ dist z.1 z.2 - (f z.1 - f z.2) := by
  have h := hf.lipschitz.dist_le_mul z.1 z.2
  have h' : |f z.1 - f z.2| ≤ dist z.1 z.2 := by
    simpa [Real.dist_eq] using h
  exact sub_nonneg.mpr ((le_abs_self _).trans h')

theorem coupling_gap (μ ν : Measure Y) (γ : IntegrableCoupling μ ν)
    (f : Y → ℝ) :
    (∑ z : Y × Y, γ.law.real {z} * (dist z.1 z.2 - (f z.1 - f z.2))) =
      γ.cost - signedDual μ ν f := by
  classical
  have hiμ : (∫ y, f y ∂μ) = ∫ z, f z.1 ∂γ.law := by
    calc
      _ = ∫ y, f y ∂γ.law.map Prod.fst :=
        congrArg (fun θ : Measure Y => ∫ y, f y ∂θ) γ.first.symm
      _ = _ := integral_map measurable_fst.aemeasurable (measurable_of_finite f).aestronglyMeasurable
  have hiν : (∫ y, f y ∂ν) = ∫ z, f z.2 ∂γ.law := by
    calc
      _ = ∫ y, f y ∂γ.law.map Prod.snd :=
        congrArg (fun θ : Measure Y => ∫ y, f y ∂θ) γ.second.symm
      _ = _ := integral_map measurable_snd.aemeasurable (measurable_of_finite f).aestronglyMeasurable
  have h1 : Integrable (fun z : Y × Y => f z.1) γ.law := Integrable.of_finite
  have h2 : Integrable (fun z : Y × Y => f z.2) γ.law := Integrable.of_finite
  change (Row.ofMeasure γ.law).expect (fun z => dist z.1 z.2 - (f z.1 - f z.2)) = _
  rw [Row.expect_eq_integral, Row.ofMeasure_measure]
  have hdiff :
      (∫ z, f z.1 - f z.2 ∂γ.law) =
        (∫ z, f z.1 ∂γ.law) - (∫ z, f z.2 ∂γ.law) := by
    simpa only [Pi.sub_apply] using (integral_sub h1 h2)
  have hslack :
      (∫ z, dist z.1 z.2 - (f z.1 - f z.2) ∂γ.law) =
        (∫ z, dist z.1 z.2 ∂γ.law) -
          (∫ z, f z.1 - f z.2 ∂γ.law) := by
    simpa only [Pi.sub_apply] using (integral_sub γ.cost_integrable (h1.sub h2))
  rw [hslack, hdiff, ← hiμ, ← hiν] <;> rfl

theorem optimal_complementary (μ ν : Measure Y) (γ : IntegrableCoupling μ ν)
    (f : Y → ℝ) (hf : IsKRTest f)
    (hp : γ.cost = couplingW1 μ ν) (hd : signedDual μ ν f = couplingW1 μ ν) :
    ∀ i j, 0 < γ.law.real {(i,j)} → f i - f j = dist i j := by
  classical
  have hgap := coupling_gap μ ν γ f
  rw [hp, hd, sub_self] at hgap
  have hn : ∀ z : Y × Y, 0 ≤ γ.law.real {z} * (dist z.1 z.2 - (f z.1 - f z.2)) :=
    fun z => mul_nonneg measureReal_nonneg (slack_nonneg hf z)
  intro i j hpos
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun z (_ : z ∈ Finset.univ) => hn z)).mp hgap (i,j) (Finset.mem_univ _)
  have hs := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hpos)
  linarith

theorem complementary_certifies (μ ν : Measure Y) (γ : IntegrableCoupling μ ν)
    (f : Y → ℝ) (hf : IsKRTest f)
    (hc : ∀ i j, 0 < γ.law.real {(i,j)} → f i - f j = dist i j) :
    γ.cost = couplingW1 μ ν ∧ signedDual μ ν f = couplingW1 μ ν := by
  classical
  have hzero : (∑ z : Y × Y, γ.law.real {z} *
      (dist z.1 z.2 - (f z.1 - f z.2))) = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    by_cases h : 0 < γ.law.real {z}
    · rw [hc z.1 z.2 h, sub_self, mul_zero]
    · have h' : γ.law.real {z} = 0 := le_antisymm (le_of_not_gt h) measureReal_nonneg
      rw [h', zero_mul]
  have hgap := coupling_gap μ ν γ f
  rw [hzero] at hgap
  have hcost : couplingW1 μ ν ≤ γ.cost :=
    csInf_le ⟨0, by rintro x ⟨η,rfl⟩; exact η.cost_nonneg⟩ ⟨γ,rfl⟩
  have hdual : signedDual μ ν f ≤ couplingW1 μ ν :=
    (le_abs_self _).trans (w1DualLE_couplingW1 μ ν ⟨γ⟩ f hf)
  constructor <;> linarith

theorem finite_exists_complementary_pair (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (y0 : Y) :
    ∃ (f : Y → ℝ) (γ : IntegrableCoupling μ ν),
      f y0 = 0 ∧ IsKRTest f ∧ signedDual μ ν f = couplingW1 μ ν ∧
      γ.cost = couplingW1 μ ν ∧
      ∀ i j, 0 < γ.law.real {(i,j)} → f i - f j = dist i j := by
  obtain ⟨f,h0,hf,hd⟩ := finite_exists_optimal_kr_potential μ ν y0
  obtain ⟨γ,hp⟩ := finite_exists_optimal_coupling μ ν
  exact ⟨f,γ,h0,hf,hd,hp,optimal_complementary μ ν γ f hf hp hd⟩

end PermanssonResearch.Probability.FiniteKR
