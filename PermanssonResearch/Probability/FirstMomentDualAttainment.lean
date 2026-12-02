import PermanssonResearch.Probability.FirstMomentKantorovichDuality
import PermanssonResearch.Probability.FiniteKRComplementarity
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! M-08a: normalized first-moment KR potentials, without a bounded-maximizer
assumption. Compactness is in the pointwise product topology; continuity of
the integral on this compact class follows from the actual finite quantizers.
The original bounded IsKRTest and couplingW1 interfaces remain unchanged. -/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped BigOperators Topology
namespace PermanssonResearch.Probability.FirstMomentAttainment
set_option autoImplicit false

variable {Y : Type*} [PseudoMetricSpace Y]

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

theorem normalized_abs_le (y0 : Y) {f : Y → ℝ} (hf : f ∈ normalizedPotentials y0)
    (y : Y) : |f y| ≤ dist y y0 := by
  have h := hf.2 y y0
  rwa [hf.1, sub_zero] at h

theorem normalized_compact (y0 : Y) : IsCompact (normalizedPotentials y0) := by
  have hbox : IsCompact {f : Y → ℝ | ∀ y, f y ∈ Icc (-dist y y0) (dist y y0)} :=
    isCompact_pi_infinite (s := fun y : Y => Icc (-dist y y0) (dist y y0))
      (fun _ => isCompact_Icc)
  apply hbox.of_isClosed_subset (normalized_closed y0)
  intro f hf y
  exact abs_le.mp (normalized_abs_le y0 hf y)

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

variable [MeasurableSpace Y] [BorelSpace Y]

noncomputable def signedDual (μ ν : Measure Y) (f : Y → ℝ) : ℝ :=
  (∫ y, f y ∂μ) - ∫ y, f y ∂ν

theorem normalized_integrable (μ : Measure Y) (y0 : Y)
    (hμ : Integrable (fun y => dist y y0) μ)
    {f : Y → ℝ} (hf : f ∈ normalizedPotentials y0) : Integrable f μ :=
  hμ.mono' (normalized_lipschitz y0 hf).continuous.measurable.aestronglyMeasurable
    (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using normalized_abs_le y0 hf y)

theorem signed_normalize (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f : Y → ℝ) (y0 : Y)
    (hμ : Integrable f μ) (hν : Integrable f ν) :
    signedDual μ ν (fun y => f y - f y0) = signedDual μ ν f := by
  have key (θ : Measure Y) [IsProbabilityMeasure θ] (hθ : Integrable f θ) :
      (∫ y, f y - f y0 ∂θ) = (∫ y, f y ∂θ) - f y0 := by
    rw [show (∫ y, f y - f y0 ∂θ) = (∫ y, f y ∂θ) - ∫ _y, f y0 ∂θ from
      by simpa only [Pi.sub_apply] using (integral_sub hθ (integrable_const (f y0)))]
    simp [integral_const, probReal_univ]
  unfold signedDual
  rw [key μ hμ, key ν hν]
  ring

theorem signed_neg (μ ν : Measure Y) (f : Y → ℝ) :
    signedDual μ ν (fun y => -f y) = -signedDual μ ν f := by
  simp only [signedDual, integral_neg] <;> ring

/-- Bounded truncations approximate the integrable normalized potential.
The bound grows with n; it is not a common supnorm-one restriction. -/
noncomputable def clip (n : ℕ) (f : Y → ℝ) (y : Y) : ℝ :=
  max (min (f y) (n : ℝ)) (-(n : ℝ))

theorem clip_abs_le (n : ℕ) (f : Y → ℝ) (y : Y) : |clip n f y| ≤ |f y| := by
  apply abs_le.mpr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨(le_min (neg_abs_le _) (by linarith [abs_nonneg (f y)])).trans (le_max_left _ _),
    max_le ((min_le_left _ _).trans (le_abs_self _)) (by linarith [abs_nonneg (f y)])⟩

theorem clip_isKRTest (n : ℕ) {f : Y → ℝ} (hf : LipschitzWith 1 f) :
    IsKRTest (clip n f) := by
  have hL : LipschitzWith 1 (clip n f) := (hf.min_const _).max_const _
  refine ⟨hL.continuous.measurable,hL,⟨(n : ℝ),fun y => ?_⟩⟩
  apply abs_le.mpr
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨le_max_right _ _,max_le (min_le_right _ _) (by linarith)⟩

theorem clip_tendsto (f : Y → ℝ) (y : Y) :
    Tendsto (fun n : ℕ => clip n f y) atTop (𝓝 (f y)) := by
  obtain ⟨N,hN⟩ := exists_nat_ge |f y|
  apply Metric.tendsto_atTop.2
  intro ε hε
  refine ⟨N,fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h := abs_le.mp (hN.trans hn')
  have he : clip n f y = f y := by
    unfold clip
    rw [min_eq_left h.2,max_eq_left h.1]
  rw [he,dist_self]
  exact hε

theorem integral_clip_tendsto (μ : Measure Y) (y0 : Y)
    (hμ : Integrable (fun y => dist y y0) μ)
    {f : Y → ℝ} (hf : f ∈ normalizedPotentials y0) :
    Tendsto (fun n : ℕ => ∫ y, clip n f y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
  exact tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n => clip n f)
    (f := f) (fun y => dist y y0)
    (fun n => (clip_isKRTest n (normalized_lipschitz y0 hf)).measurable.aestronglyMeasurable)
    hμ (fun n => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact (clip_abs_le n f y).trans (normalized_abs_le y0 hf y))
    (ae_of_all _ fun y => clip_tendsto f y)

variable [SeparableSpace Y]

theorem firstMoment_signed_le (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (y0 : Y)
    (hμ : Integrable (fun y => dist y y0) μ) (hν : Integrable (fun y => dist y y0) ν)
    {f : Y → ℝ} (hf : f ∈ normalizedPotentials y0) :
    signedDual μ ν f ≤ couplingW1 μ ν := by
  have ht : Tendsto (fun n : ℕ => signedDual μ ν (clip n f)) atTop
      (𝓝 (signedDual μ ν f)) :=
    (integral_clip_tendsto μ y0 hμ hf).sub (integral_clip_tendsto ν y0 hν hf)
  have hb : ∀ n : ℕ, signedDual μ ν (clip n f) ≤ couplingW1 μ ν := by
    intro n
    exact (le_abs_self (signedDual μ ν (clip n f))).trans
      (firstMoment_w1DualLE_couplingW1 μ ν y0 hμ hν (clip n f)
        (clip_isKRTest n (normalized_lipschitz y0 hf)))
  exact ge_of_tendsto' ht hb

section Quantized

variable [Nonempty Y]
open FirstMomentQuantization

noncomputable def quantizedIntegral (μ : Measure Y) (y0 : Y) (n : ℕ)
    (f : Y → ℝ) : ℝ :=
  ∑ i : Fin (n+1), (μ.map (finiteIndex (centers y0) n)).real {i} * f (center y0 n i)

theorem quantizedIntegral_continuous (μ : Measure Y) (y0 : Y) (n : ℕ) :
    Continuous (quantizedIntegral μ y0 n) := by
  unfold quantizedIntegral
  fun_prop

theorem quantizedIntegral_eq (μ : Measure Y) [IsProbabilityMeasure μ]
    (y0 : Y) (n : ℕ) (f : Y → ℝ) :
    quantizedIntegral μ y0 n f = ∫ y, f (quantizer y0 n y) ∂μ := by
  let t : Y → Fin (n+1) := finiteIndex (centers y0) n
  let c : Fin (n+1) → Y := center y0 n
  have ht : Measurable t := finiteIndex_measurable _ _
  haveI : IsProbabilityMeasure (μ.map t) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2 inferInstance
  calc
    _ = ∫ i, f (c i) ∂μ.map t := by
      rw [integral_fintype (Integrable.of_finite (μ := μ.map t) (f := fun i => f (c i)))] <;> rfl
    _ = _ := integral_map ht.aemeasurable (measurable_of_finite _).aestronglyMeasurable

theorem quantized_integrable (μ : Measure Y) [IsProbabilityMeasure μ]
    (y0 : Y) (n : ℕ) (f : Y → ℝ) :
    Integrable (fun y => f (quantizer y0 n y)) μ := by
  let g : Fin (n+1) → ℝ := fun i => f (center y0 n i)
  exact Integrable.of_bound
    ((measurable_of_finite g).comp (finiteIndex_measurable (centers y0) n)).aestronglyMeasurable
    (FiniteLipschitzExtension.radius g) (ae_of_all _ fun y => by
      simpa only [Real.norm_eq_abs, g, quantizer] using
        FiniteLipschitzExtension.value_le_radius g (finiteIndex (centers y0) n y))

theorem integral_quantized_error (μ : Measure Y) [IsProbabilityMeasure μ]
    (y0 : Y) (hμ : Integrable (fun y => dist y y0) μ) (n : ℕ)
    {f : Y → ℝ} (hf : f ∈ normalizedPotentials y0) :
    |(∫ y, f y ∂μ) - quantizedIntegral μ y0 n f| ≤ ∫ y, error y0 n y ∂μ := by
  have h1 := normalized_integrable μ y0 hμ hf
  have h2 := quantized_integrable μ y0 n f
  rw [quantizedIntegral_eq]
  have he : (∫ y, f y ∂μ) - (∫ y, f (quantizer y0 n y) ∂μ) =
      ∫ y, f y - f (quantizer y0 n y) ∂μ := by
    symm
    simpa only [Pi.sub_apply] using (integral_sub h1 h2)
  rw [he]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (h1.sub h2).abs (error_integrable μ y0 hμ n)
  intro y
  exact hf.2 y (quantizer y0 n y)

/-- The integral is continuous on the compact normalized class in the
pointwise topology, not on all functions. Approximation error is uniform
over the class because it is bounded by the actual quantization error. -/
theorem integral_continuousOn (μ : Measure Y) [IsProbabilityMeasure μ]
    (y0 : Y) (hμ : Integrable (fun y => dist y y0) μ) :
    ContinuousOn (fun f : Y → ℝ => ∫ y, f y ∂μ) (normalizedPotentials y0) := by
  rw [Metric.continuousOn_iff']
  intro f hf ε hε
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.1 (integral_error_tendsto μ y0 hμ) (ε/3)
    (by linarith)
  have he : (∫ y, error y0 n y ∂μ) < ε/3 := by
    have hh := hn n le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (error_nonneg y0 n))] at hh
  have hcont : ContinuousAt (quantizedIntegral μ y0 n) f :=
    (quantizedIntegral_continuous μ y0 n).continuousAt
  have hc := Metric.continuousAt_iff'.1 hcont (ε/3) (by linarith)
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : normalizedPotentials y0 ∈ 𝓝[normalizedPotentials y0] f)]
    with g hg hgmem
  have h1 : dist (∫ y, g y ∂μ) (quantizedIntegral μ y0 n g) ≤
      ∫ y, error y0 n y ∂μ := by
    simpa only [Real.dist_eq] using integral_quantized_error μ y0 hμ n hgmem
  have h2 : dist (quantizedIntegral μ y0 n f) (∫ y, f y ∂μ) ≤
      ∫ y, error y0 n y ∂μ := by
    rw [dist_comm, Real.dist_eq]
    exact integral_quantized_error μ y0 hμ n hf
  have h3 := dist_triangle (quantizedIntegral μ y0 n g)
    (quantizedIntegral μ y0 n f) (∫ y, f y ∂μ)
  exact (dist_triangle _ (quantizedIntegral μ y0 n g) _).trans_lt
    (by linarith only [h1,h2,h3,hg,he])

theorem signed_continuousOn (μ ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (y0 : Y)
    (hμ : Integrable (fun y => dist y y0) μ) (hν : Integrable (fun y => dist y y0) ν) :
    ContinuousOn (signedDual μ ν) (normalizedPotentials y0) :=
  (integral_continuousOn μ y0 hμ).sub (integral_continuousOn ν y0 hν)

end Quantized

/-- Literal signed dual attainment under the original first-moment hypotheses.
No optimal coupling, completeness, common norm bound or finite carrier assumed. -/
theorem firstMoment_exists_optimal_potential (μ ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (y0 : Y)
    (hμ : Integrable (fun y => dist y y0) μ) (hν : Integrable (fun y => dist y y0) ν) :
    ∃ f : Y → ℝ, f ∈ normalizedPotentials y0 ∧ Integrable f μ ∧ Integrable f ν ∧
      signedDual μ ν f = couplingW1 μ ν := by
  letI : Nonempty Y := ⟨y0⟩
  obtain ⟨f,hf,hm⟩ := (normalized_compact y0).exists_isMaxOn
    (normalized_nonempty y0) (signed_continuousOn μ ν y0 hμ hν)
  refine ⟨f,hf,normalized_integrable μ y0 hμ hf,normalized_integrable ν y0 hν hf,
    le_antisymm (firstMoment_signed_le μ ν y0 hμ hν hf) ?_⟩
  apply firstMoment_couplingW1_le_of_w1DualLE μ ν y0 hμ hν
  intro g hg
  let g0 : Y → ℝ := fun y => g y - g y0
  have hg0 : g0 ∈ normalizedPotentials y0 := normalize_mem y0 hg.lipschitz
  have hn := normalized_neg y0 hg0
  have hp : signedDual μ ν g0 ≤ signedDual μ ν f := by
    first | exact hm hg0 | exact hm g0 hg0
  have hq : signedDual μ ν (fun y => -g0 y) ≤ signedDual μ ν f := by
    first | exact hm hn | exact hm _ hn
  rw [signed_neg] at hq
  have he : signedDual μ ν g0 = signedDual μ ν g :=
    signed_normalize μ ν g y0 (hg.integrable μ) (hg.integrable ν)
  rw [he] at hp hq
  change |signedDual μ ν g| ≤ signedDual μ ν f
  exact abs_le.mpr ⟨by linarith,hp⟩

/-- The extension is literal on the finite profile, not a second metric or
a second signed objective. -/
theorem finite_normalized_compatibility [Fintype Y] (y0 : Y) :
    normalizedPotentials y0 = FiniteKR.normalizedPotentials y0 := rfl

theorem finite_signed_compatibility [Fintype Y] [MeasurableSingletonClass Y]
    (μ ν : Measure Y) (f : Y → ℝ) :
    signedDual μ ν f = FiniteKR.signedDual μ ν f := rfl

end PermanssonResearch.Probability.FirstMomentAttainment
