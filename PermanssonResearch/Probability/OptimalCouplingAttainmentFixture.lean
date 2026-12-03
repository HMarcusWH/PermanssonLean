import PermanssonResearch.Probability.JointKRAttainment
import PermanssonResearch.Probability.FirstMomentKRAttainmentFixture
import Mathlib.Topology.Order.Compact

/-! Two genuine infinite-support geometric marginals. The successor graph
attains cost one. The independent coupling is feasible but not optimal.
A second actual finite fixture has two different attaining plans.
The older point-mass, bounded-potential and first-moment controls are reused. -/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture
open Fixture
set_option autoImplicit false
noncomputable section

def shifted : Measure ℕ := target.map Nat.succ

theorem succ_measurable : Measurable Nat.succ := measurable_of_countable _

instance : IsProbabilityMeasure shifted := by
  unfold shifted
  exact (Measure.isProbabilityMeasure_map_iff succ_measurable.aemeasurable).2 inferInstance

theorem shifted_moment : Integrable (fun n : ℕ => dist n 0) shifted := by
  unfold shifted
  apply (integrable_map_measure
    (measurable_of_countable (fun n : ℕ => dist n 0)).aestronglyMeasurable
    succ_measurable.aemeasurable).2
  simpa [Function.comp_def, nat_dist_zero, Nat.cast_succ] using
    (target_moment.add (integrable_const (1 : ℝ)))

theorem shifted_atom (n : ℕ) : shifted {n+1} = target {n} := by
  unfold shifted
  rw [Measure.map_apply succ_measurable (measurableSet_singleton _)]
  congr 1
  ext k
  simp [Nat.succ_eq_add_one]

theorem target_atom_ne_zero (n : ℕ) : target {n} ≠ 0 := by
  intro h
  have hp := target_atom_positive n
  simp [measureReal_def,h] at hp

theorem shifted_atom_ne_zero (n : ℕ) : shifted {n+1} ≠ 0 := by
  rw [shifted_atom]
  exact target_atom_ne_zero n

def successorGraph (n : ℕ) : ℕ × ℕ := (n,n+1)

theorem successorGraph_measurable : Measurable successorGraph := measurable_of_countable _

theorem successor_distance (n : ℕ) : dist n (n+1) = 1 := by
  rw [Nat.dist_eq]
  have h : (n : ℝ) - ((n+1 : ℕ) : ℝ) = -1 := by push_cast; ring
  rw [h]
  norm_num

def successorCoupling : IntegrableCoupling target shifted where
  law := target.map successorGraph
  isProbability := (Measure.isProbabilityMeasure_map_iff successorGraph_measurable.aemeasurable).2 inferInstance
  first := by
    rw [Measure.map_map measurable_fst successorGraph_measurable]
    change target.map (fun n : ℕ => n) = target
    simp
  second := by
    rw [Measure.map_map measurable_snd successorGraph_measurable]
    rfl
  cost_integrable := by
    apply (integrable_map_measure
      (measurable_of_countable (fun z : ℕ × ℕ => dist z.1 z.2)).aestronglyMeasurable
      successorGraph_measurable.aemeasurable).2
    simpa [Function.comp_def,successorGraph,successor_distance] using
      (integrable_const (1 : ℝ) : Integrable (fun _ : ℕ => (1 : ℝ)) target)

theorem successor_cost : successorCoupling.cost = 1 := by
  change (∫ z, dist z.1 z.2 ∂target.map successorGraph) = 1
  rw [integral_map successorGraph_measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp [successorGraph, successor_distance]

theorem successor_complementary :
    ∀ᵐ z ∂successorCoupling.law, potential z.1 - potential z.2 = dist z.1 z.2 := by
  change ∀ᵐ z ∂target.map successorGraph, potential z.1 - potential z.2 = dist z.1 z.2
  apply (ae_map_iff successorGraph_measurable.aemeasurable MeasurableSet.of_discrete).2
  exact ae_of_all _ fun n => by
    simp [successorGraph,potential,successor_distance,Nat.cast_add] <;> ring

theorem successor_optimal : successorCoupling.cost = couplingW1 target shifted :=
  (ae_complementary_certifies target shifted successorCoupling 0 target_moment shifted_moment
    potential_normalized successor_complementary).1

theorem shifted_dual_attains : signedDual target shifted potential = couplingW1 target shifted :=
  (ae_complementary_certifies target shifted successorCoupling 0 target_moment shifted_moment
    potential_normalized successor_complementary).2

theorem shifted_W1 : couplingW1 target shifted = 1 := by
  rw [← successor_optimal, successor_cost]

def independentCoupling : IntegrableCoupling target shifted where
  law := target.prod shifted
  isProbability := inferInstance
  first := by simp
  second := by simp
  cost_integrable := FinitePartition.distance_integrable_of_marginals target shifted
    (target.prod shifted) (by simp) (by simp) 0 target_moment shifted_moment

theorem independent_bad_atom : independentCoupling.law {(2,1)} ≠ 0 := by
  have he : ({(2,1)} : Set (ℕ × ℕ)) = ({2} : Set ℕ) ×ˢ ({1} : Set ℕ) := by
    ext z
    rcases z with ⟨i,j⟩
    simp
  change (target.prod shifted) {(2,1)} ≠ 0
  rw [he, Measure.prod_prod]
  exact mul_ne_zero (target_atom_ne_zero 2) (shifted_atom_ne_zero 0)

theorem independent_not_complementary :
    ¬ (∀ᵐ z ∂independentCoupling.law, potential z.1 - potential z.2 = dist z.1 z.2) := by
  intro h
  have hnull := ae_iff.mp h
  have hsub : ({(2,1)} : Set (ℕ × ℕ)) ⊆
      {z | ¬ potential z.1 - potential z.2 = dist z.1 z.2} := by
    intro z hz
    have he : z = (2,1) := Set.mem_singleton_iff.mp hz
    subst z
    norm_num [potential,Nat.dist_eq]
  exact independent_bad_atom (measure_mono_null hsub hnull)

theorem independent_not_optimal : independentCoupling.cost ≠ couplingW1 target shifted := by
  intro h
  exact independent_not_complementary
    (optimal_ae_complementary target shifted independentCoupling 0 target_moment shifted_moment
      potential_normalized h shifted_dual_attains)

theorem independent_cost_strict : 1 < independentCoupling.cost := by
  have hle : couplingW1 target shifted ≤ independentCoupling.cost :=
    csInf_le ⟨0, by rintro c ⟨γ,rfl⟩; exact γ.cost_nonneg⟩ ⟨independentCoupling,rfl⟩
  rw [← shifted_W1]
  exact lt_of_le_of_ne hle (Ne.symm independent_not_optimal)

theorem shifted_joint_pair :
    ∃ (γ : IntegrableCoupling target shifted) (f : ℕ → ℝ),
      γ.cost = couplingW1 target shifted ∧ f ∈ normalizedPotentials (0 : ℕ) ∧
      Integrable f target ∧ Integrable f shifted ∧ signedDual target shifted f = couplingW1 target shifted ∧
      (∀ᵐ z ∂γ.law, f z.1 - f z.2 = dist z.1 z.2) :=
  firstMoment_exists_optimal_kr_pair target shifted 0 target_moment shifted_moment

theorem wrong_first_marginal : successorCoupling.law.map Prod.fst ≠ source := by
  rw [successorCoupling.first]
  intro h
  have h1 := congrArg (fun m : Measure ℕ => m {1}) h
  have hz : source {1} = 0 := by simp [source]
  rw [hz] at h1
  exact target_atom_ne_zero 1 h1

theorem wrong_second_marginal : successorCoupling.law.map Prod.snd ≠ target := by
  rw [successorCoupling.second]
  intro h
  have h0 := congrArg (fun m : Measure ℕ => m {0}) h
  have hz : shifted {0} = 0 := by
    unfold shifted
    rw [Measure.map_apply succ_measurable (measurableSet_singleton _)]
    have he : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by ext n; simp
    rw [he,measure_empty]
  rw [hz] at h0
  exact target_atom_ne_zero 0 h0.symm

theorem zero_truncation_not_full :
    truncatedCost 0 (asProbabilityCoupling successorCoupling) ≠ successorCoupling.cost := by
  rw [successor_cost]
  have hz : truncatedCost 0 (asProbabilityCoupling successorCoupling) = 0 := by
    unfold truncatedCost
    have he : (fun z : ℕ × ℕ => truncatedTransportCost 0 z) = 0 := by
      funext z
      rw [truncatedTransportCost_apply, Nat.cast_zero]
      exact min_eq_right dist_nonneg
    rw [he]
    simp
  rw [hz]
  norm_num

def diagonalCoupling : IntegrableCoupling target target where
  law := target.map (fun n => (n,n))
  isProbability := (Measure.isProbabilityMeasure_map_iff
    (measurable_of_countable (fun n : ℕ => (n,n))).aemeasurable).2 inferInstance
  first := by rw [Measure.map_map measurable_fst (measurable_of_countable _)]; simp [Function.comp_def]
  second := by rw [Measure.map_map measurable_snd (measurable_of_countable _)]; simp [Function.comp_def]
  cost_integrable := by
    apply (integrable_map_measure
      (measurable_of_countable (fun z : ℕ × ℕ => dist z.1 z.2)).aestronglyMeasurable
      (measurable_of_countable (fun n : ℕ => (n,n))).aemeasurable).2
    simp [Function.comp_def]

theorem diagonal_cost_zero : diagonalCoupling.cost = 0 := by
  change (∫ z, dist z.1 z.2 ∂target.map (fun n => (n,n))) = 0
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp

theorem diagonal_optimal : diagonalCoupling.cost = couplingW1 target target := by
  rw [diagonal_cost_zero, equal_law_zero]

/-- Actual two-atom probability laws, used for nonuniqueness of the primal
optimizer rather than only nonuniqueness of the dual potential. -/
def twoAtoms {T : Type*} [MeasurableSpace T] (a b : T) : Measure T :=
  ((1/2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac a +
    ((1/2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac b

theorem twoAtoms_probability {T : Type*} [MeasurableSpace T] (a b : T) :
    IsProbabilityMeasure (twoAtoms a b) := by
  constructor
  simp only [twoAtoms, Measure.add_apply, MeasurableSet.univ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add]
  norm_num

theorem twoAtoms_map {T V : Type*} [MeasurableSpace T] [MeasurableSpace V]
    {f : T → V} (hf : Measurable f) (a b : T) :
    (twoAtoms a b).map f = twoAtoms (f a) (f b) := by
  simp only [twoAtoms, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_dirac' hf]

theorem twoAtoms_integrable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    (a b : T) (f : T → ℝ) : Integrable f (twoAtoms a b) := by
  have ha : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  have hb : Integrable f (Measure.dirac b) := integrable_dirac (by simp)
  unfold twoAtoms
  exact (ha.smul_measure (by simp)).add_measure (hb.smul_measure (by simp))

theorem twoAtoms_integral {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T]
    (a b : T) (f : T → ℝ) :
    (∫ x, f x ∂twoAtoms a b) = (1/2 : ℝ)*f a + (1/2 : ℝ)*f b := by
  have ha : Integrable f (((1/2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hb : Integrable f (((1/2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [twoAtoms, integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [smul_eq_mul]

def tiedSource : Measure ℕ := twoAtoms 0 1
def tiedTarget : Measure ℕ := twoAtoms 2 3
instance : IsProbabilityMeasure tiedSource := twoAtoms_probability _ _
instance : IsProbabilityMeasure tiedTarget := twoAtoms_probability _ _

def tiedLaw (cross : Bool) : Measure (ℕ × ℕ) :=
  twoAtoms (0, if cross then 3 else 2) (1, if cross then 2 else 3)

def tiedCoupling (cross : Bool) : IntegrableCoupling tiedSource tiedTarget where
  law := tiedLaw cross
  isProbability := twoAtoms_probability _ _
  first := by
    unfold tiedLaw
    rw [twoAtoms_map measurable_fst]
    rfl
  second := by
    unfold tiedLaw
    rw [twoAtoms_map measurable_snd]
    cases cross <;> simp [tiedTarget, twoAtoms, add_comm]
  cost_integrable := twoAtoms_integrable _ _ _

theorem tied_cost (cross : Bool) : (tiedCoupling cross).cost = 2 := by
  change (∫ z, dist z.1 z.2 ∂tiedLaw cross) = 2
  unfold tiedLaw
  rw [twoAtoms_integral]
  cases cross <;> norm_num [Nat.dist_eq]

theorem tied_W1 : couplingW1 tiedSource tiedTarget = 2 := by
  have hd : signedDual tiedSource tiedTarget potential = 2 := by
    unfold signedDual tiedSource tiedTarget
    rw [twoAtoms_integral, twoAtoms_integral]
    norm_num [potential]
  have hb := firstMoment_signed_le tiedSource tiedTarget 0
    (twoAtoms_integrable _ _ _) (twoAtoms_integrable _ _ _) potential_normalized
  rw [hd] at hb
  apply le_antisymm _ hb
  have hp : couplingW1 tiedSource tiedTarget ≤ (tiedCoupling false).cost :=
    csInf_le ⟨0, by rintro c ⟨γ,rfl⟩; exact γ.cost_nonneg⟩ ⟨tiedCoupling false,rfl⟩
  rwa [tied_cost] at hp

theorem tied_optimal (cross : Bool) : (tiedCoupling cross).cost = couplingW1 tiedSource tiedTarget := by
  rw [tied_cost,tied_W1]

theorem tied_plans_distinct : (tiedCoupling false).law ≠ (tiedCoupling true).law := by
  intro h
  have he := congrArg (fun m : Measure (ℕ × ℕ) => m {(0,2)}) h
  change tiedLaw false {(0,2)} = tiedLaw true {(0,2)} at he
  norm_num [tiedLaw,twoAtoms,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply,Set.indicator_apply] at he

/-- The probability-measure space itself is not compact on the unbounded
discrete carrier. Fixed marginals, not an unrestricted space, are essential
to the compact-minimization argument. -/
theorem allProbabilities_not_compact : ¬ IsCompact (Set.univ : Set (ProbabilityMeasure ℕ)) := by
  intro hc
  have hc' : IsCompact (closure (Set.univ : Set (ProbabilityMeasure ℕ))) := by simpa using hc
  have ht := isTightMeasureSet_of_isCompact_closure hc'
  obtain ⟨K,hK,hbound⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
      ((1/2 : ℝ≥0) : ℝ≥0∞) (by norm_num)
  obtain ⟨a,ha⟩ := hK.bddAbove
  let δ : ProbabilityMeasure ℕ := ⟨Measure.dirac (a+1),inferInstance⟩
  have hδ : (δ : Measure ℕ) ∈ {((μ : ProbabilityMeasure ℕ) : Measure ℕ) |
      μ ∈ (Set.univ : Set (ProbabilityMeasure ℕ))} := ⟨δ,Set.mem_univ _,rfl⟩
  have h := hbound _ hδ
  have hn : a+1 ∈ Kᶜ := by
    change ¬ a+1 ∈ K
    intro hn
    have hh := ha hn
    omega
  change Measure.dirac (a+1) Kᶜ ≤ ((1/2 : ℝ≥0) : ℝ≥0∞) at h
  rw [Measure.dirac_apply_of_mem hn] at h
  norm_num at h

end
end PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture
