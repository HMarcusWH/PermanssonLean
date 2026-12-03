import PermanssonResearch.Probability.KRComplementaryEquality
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Nat

/-! A genuinely infinite carrier with an exact geometric probability law.
Every natural-number atom of the target has positive mass. The normalized
unbounded potential attains W1 = 1; no original bounded KR test attains it. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace PermanssonResearch.Probability.FirstMomentAttainment.Fixture
set_option autoImplicit false

noncomputable def half : unitInterval := ⟨1/2, by constructor <;> norm_num⟩

theorem half_ne_zero : half ≠ 0 := by
  intro h
  have he := congrArg Subtype.val h
  norm_num [half] at he

theorem half_ne_one : half ≠ 1 := by
  intro h
  have he := congrArg Subtype.val h
  norm_num [half] at he

noncomputable def source : Measure ℕ := Measure.dirac 0
noncomputable def target : Measure ℕ := geometricMeasure half

instance : IsProbabilityMeasure source := by unfold source; infer_instance
instance : IsProbabilityMeasure target := by unfold target; infer_instance

theorem target_atom_real (n : ℕ) : target.real {n} = (1/2 : ℝ)^n * (1/2) := by
  unfold target
  rw [geometricMeasure_real_singleton half_ne_zero]
  norm_num [half]

theorem target_atom_positive (n : ℕ) : 0 < target.real {n} := by
  rw [target_atom_real]
  positivity

theorem nat_dist_zero (n : ℕ) : dist n 0 = (n : ℝ) := by
  rw [Nat.dist_eq]
  simp [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)]

theorem mean_series : HasSum (fun n : ℕ => (1/2 : ℝ)^n * (1/2) * (n : ℝ)) 1 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2 : ℝ))
    (by norm_num)).mul_right (1/2 : ℝ)
  have he : (fun n : ℕ => (1/2 : ℝ)^n * (1/2) * (n : ℝ)) =
      (fun n : ℕ => (n : ℝ) * (1/2)^n * (1/2)) := by
    funext n
    ring
  rw [he]
  convert h using 1 <;> norm_num

theorem source_moment : Integrable (fun n : ℕ => dist n 0) source := by
  unfold source
  exact integrable_dirac (by simp)

theorem target_moment : Integrable (fun n : ℕ => dist n 0) target := by
  unfold target
  rw [integrable_geometricMeasure_iff half_ne_zero]
  have he : (fun n : ℕ => (1 - (half : ℝ))^n * (half : ℝ) * ‖dist n 0‖) =
      (fun n : ℕ => (1/2 : ℝ)^n * (1/2) * (n : ℝ)) := by
    funext n
    norm_num [half,nat_dist_zero,Real.norm_eq_abs,abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity)]
  rw [he]
  exact mean_series.summable

theorem target_mean : (∫ n, dist n 0 ∂target) = 1 := by
  unfold target
  rw [integral_geometricMeasure half_ne_zero]
  have he : (fun n : ℕ => ((1 - (half : ℝ))^n * (half : ℝ)) • dist n 0) =
      (fun n : ℕ => (1/2 : ℝ)^n * (1/2) * (n : ℝ)) := by
    funext n
    norm_num [half,nat_dist_zero,smul_eq_mul]
  rw [he]
  exact mean_series.tsum_eq

noncomputable def potential (n : ℕ) : ℝ := -(n : ℝ)

theorem potential_normalized : potential ∈ normalizedPotentials (0 : ℕ) := by
  refine ⟨by simp [potential],?_⟩
  intro i j
  change |(-(i : ℝ)) - (-(j : ℝ))| ≤ dist i j
  rw [Nat.dist_eq]
  have he : (-(i : ℝ)) - (-(j : ℝ)) = -((i : ℝ)-(j : ℝ)) := by ring
  rw [he,abs_neg]

def graph (n : ℕ) : ℕ × ℕ := (0,n)

theorem graph_measurable : Measurable graph := measurable_of_countable _

/-- An explicit actual probability coupling, not a prescribed optimum. -/
noncomputable def actualCoupling : IntegrableCoupling source target where
  law := target.map graph
  isProbability := (Measure.isProbabilityMeasure_map_iff graph_measurable.aemeasurable).2 inferInstance
  first := by
    rw [Measure.map_map measurable_fst graph_measurable]
    change target.map (fun _ : ℕ => (0 : ℕ)) = source
    simp [Measure.map_const,source]
  second := by
    rw [Measure.map_map measurable_snd graph_measurable]
    change target.map (fun n : ℕ => n) = target
    simp
  cost_integrable := by
    apply (integrable_map_measure
      (measurable_of_countable (fun z : ℕ × ℕ => dist z.1 z.2)).aestronglyMeasurable
      graph_measurable.aemeasurable).2
    simpa [Function.comp_def,graph,dist_comm] using target_moment

theorem actual_cost : actualCoupling.cost = 1 := by
  change (∫ z, dist z.1 z.2 ∂target.map graph) = 1
  rw [integral_map graph_measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simpa [graph,dist_comm] using target_mean

theorem graph_atom (n : ℕ) : actualCoupling.law {(0,n)} = target {n} := by
  change target.map graph {(0,n)} = _
  rw [Measure.map_apply graph_measurable (measurableSet_singleton _)]
  congr 1
  ext k
  simp [graph]

theorem graph_atom_ne_zero (n : ℕ) : actualCoupling.law {(0,n)} ≠ 0 := by
  rw [graph_atom]
  intro h
  have hp := target_atom_positive n
  simp [measureReal_def,h] at hp

theorem actual_complementary :
    ∀ᵐ z ∂actualCoupling.law, potential z.1 - potential z.2 = dist z.1 z.2 := by
  change ∀ᵐ z ∂target.map graph, potential z.1 - potential z.2 = dist z.1 z.2
  apply (ae_map_iff graph_measurable.aemeasurable MeasurableSet.of_discrete).2
  exact ae_of_all _ fun n => by
    simp [graph,potential,dist_comm (0 : ℕ) n,nat_dist_zero]

theorem actual_optimal : actualCoupling.cost = couplingW1 source target :=
  (ae_complementary_certifies source target actualCoupling 0 source_moment target_moment
    potential_normalized actual_complementary).1

theorem actual_dual_attains : signedDual source target potential = couplingW1 source target :=
  (ae_complementary_certifies source target actualCoupling 0 source_moment target_moment
    potential_normalized actual_complementary).2

theorem actual_W1 : couplingW1 source target = 1 := by
  rw [← actual_optimal,actual_cost]

theorem signed_value : signedDual source target potential = 1 := by
  rw [actual_dual_attains,actual_W1]

theorem reverse_value : signedDual source target (fun n => -potential n) = -1 := by
  rw [signed_neg,signed_value]

theorem all_graph_atoms_saturate {f : ℕ → ℝ}
    (h : ∀ᵐ z ∂actualCoupling.law, f z.1 - f z.2 = dist z.1 z.2) (n : ℕ) :
    f 0 - f n = (n : ℝ) := by
  have hz : f 0 - f n = dist (0 : ℕ) n := by
    by_contra hn
    have hnull := ae_iff.mp h
    have hsub : ({(0,n)} : Set (ℕ × ℕ)) ⊆
        {z | ¬ f z.1 - f z.2 = dist z.1 z.2} := by
      intro z hz
      have he : z = (0,n) := Set.mem_singleton_iff.mp hz
      subst z
      exact hn
    exact graph_atom_ne_zero n (measure_mono_null hsub hnull)
  simpa [dist_comm (0 : ℕ) n,nat_dist_zero] using hz

/-- The original bounded class still identifies the supremum but does not
contain an attaining witness for this concrete first-moment pair. -/
theorem no_bounded_signed_attainer :
    ¬ ∃ f : ℕ → ℝ, IsKRTest f ∧ signedDual source target f = couplingW1 source target := by
  rintro ⟨f,hf,hd⟩
  let g : ℕ → ℝ := fun n => f n - f 0
  have hg : g ∈ normalizedPotentials (0 : ℕ) := normalize_mem 0 hf.lipschitz
  have hdg : signedDual source target g = couplingW1 source target := by
    rw [show signedDual source target g = signedDual source target f from
      signed_normalize source target f 0 (hf.integrable source) (hf.integrable target),hd]
  have hc := optimal_ae_complementary source target actualCoupling 0
    source_moment target_moment hg actual_optimal hdg
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C)
  have he := all_graph_atoms_saturate hc n
  change (f 0 - f 0) - (f n - f 0) = (n : ℝ) at he
  have h1 := (abs_le.mp (hC 0)).2
  have h2 := (abs_le.mp (hC n)).1
  linarith

theorem no_bounded_absolute_attainer :
    ¬ ∃ f : ℕ → ℝ, IsKRTest f ∧ |signedDual source target f| = couplingW1 source target := by
  rintro ⟨f,hf,he⟩
  by_cases hn : 0 ≤ signedDual source target f
  · rw [abs_of_nonneg hn] at he
    exact no_bounded_signed_attainer ⟨f,hf,he⟩
  · rw [abs_of_neg (lt_of_not_ge hn)] at he
    exact no_bounded_signed_attainer ⟨fun n => -f n,hf.neg,by rw [signed_neg,he]⟩

theorem clipped_strict (n : ℕ) : signedDual source target (clip n potential) < 1 := by
  have ht := clip_isKRTest n (normalized_lipschitz 0 potential_normalized)
  have h := (le_abs_self (signedDual source target (clip n potential))).trans
    (firstMoment_w1DualLE_couplingW1 source target 0 source_moment target_moment _ ht)
  rw [actual_W1] at h
  apply lt_of_le_of_ne h
  intro he
  exact no_bounded_signed_attainer ⟨clip n potential,ht,he.trans actual_W1.symm⟩

theorem clipped_converges :
    Tendsto (fun n : ℕ => signedDual source target (clip n potential)) atTop (𝓝 1) := by
  have h := (integral_clip_tendsto source 0 source_moment potential_normalized).sub
    (integral_clip_tendsto target 0 target_moment potential_normalized)
  change Tendsto (fun n => signedDual source target (clip n potential)) atTop
    (𝓝 (signedDual source target potential)) at h
  simpa only [signed_value] using h

theorem equal_law_zero : couplingW1 target target = 0 := by
  apply le_antisymm
  · exact firstMoment_couplingW1_le_of_w1DualLE target target 0 target_moment target_moment
      (W1DualLE.refl target)
  · exact (firstMoment_w1DualLE_couplingW1 target target 0 target_moment target_moment).nonneg

theorem equal_law_distinct_potentials :
    potential ∈ normalizedPotentials (0 : ℕ) ∧
      (fun n => -potential n) ∈ normalizedPotentials (0 : ℕ) ∧
      signedDual target target potential = couplingW1 target target ∧
      signedDual target target (fun n => -potential n) = couplingW1 target target ∧
      potential 1 ≠ (fun n => -potential n) 1 := by
  refine ⟨potential_normalized,normalized_neg 0 potential_normalized,?_,?_,?_⟩
  · simp [signedDual,equal_law_zero]
  · simp [signedDual,equal_law_zero]
  · norm_num [potential]

/-- The same geometric mass, moved to 2^n, has no finite first moment.
This is a real probability measure, not an arithmetic-only divergent series. -/
def exponentialPoint (n : ℕ) : ℕ := 2^n

noncomputable def heavyTarget : Measure ℕ := target.map exponentialPoint

theorem heavyTarget_probability : IsProbabilityMeasure heavyTarget := by
  unfold heavyTarget
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable exponentialPoint).aemeasurable).2 inferInstance

theorem heavyTarget_no_first_moment :
    ¬ Integrable (fun n : ℕ => dist n 0) heavyTarget := by
  intro hi
  have hp := (integrable_map_measure
    (measurable_of_countable (fun n : ℕ => dist n 0)).aestronglyMeasurable
    (measurable_of_countable exponentialPoint).aemeasurable).1 hi
  change Integrable (fun n : ℕ => dist (2^n : ℕ) 0) target at hp
  unfold target at hp
  have hs := (integrable_geometricMeasure_iff half_ne_zero).1 hp
  have he : (fun n : ℕ => (1 - (half : ℝ))^n * (half : ℝ) *
      ‖dist (2^n : ℕ) 0‖) = fun _ : ℕ => (1/2 : ℝ) := by
    funext n
    rw [nat_dist_zero,Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ ((2^n : ℕ) : ℝ) by positivity),Nat.cast_pow]
    change (1-(1/2 : ℝ))^n * (1/2 : ℝ) * (2 : ℝ)^n = 1/2
    have hh : (1-(1/2 : ℝ))^n * (2 : ℝ)^n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = ((1-(1/2 : ℝ))^n * (2 : ℝ)^n) * (1/2 : ℝ) := by ring
      _ = _ := by rw [hh,one_mul]
  rw [he] at hs
  have hz : (1/2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
  norm_num at hz

theorem reverse_not_complementary :
    ¬ (∀ᵐ z ∂actualCoupling.law, (-potential z.1) - (-potential z.2) = dist z.1 z.2) := by
  intro h
  have he := all_graph_atoms_saturate (f := fun n => -potential n) h 1
  norm_num [potential] at he

theorem excessive_slope_rejected :
    ¬ (fun n : ℕ => -(2 : ℝ) * (n : ℝ)) ∈ normalizedPotentials (0 : ℕ) := by
  intro h
  have he := h.2 0 1
  norm_num [Nat.dist_eq] at he

theorem general_attainment_on_fixture :
    ∃ f : ℕ → ℝ, f ∈ normalizedPotentials (0 : ℕ) ∧
      Integrable f source ∧ Integrable f target ∧
      signedDual source target f = couplingW1 source target :=
  firstMoment_exists_optimal_potential source target 0 source_moment target_moment

theorem conditional_pair_on_fixture :
    ∃ f : ℕ → ℝ, f ∈ normalizedPotentials (0 : ℕ) ∧
      Integrable f source ∧ Integrable f target ∧
      signedDual source target f = couplingW1 source target ∧
      (∀ᵐ z ∂actualCoupling.law, f z.1 - f z.2 = dist z.1 z.2) :=
  exists_potential_for_optimal_coupling source target actualCoupling 0
    source_moment target_moment actual_optimal

end PermanssonResearch.Probability.FirstMomentAttainment.Fixture
