import PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch
import PermanssonResearch.Quotient.DiscountedOriginalMargin
import PermanssonLean.Regime.Perturbation

/-! M-06 / later Q1b. This is a law-indexed comparison family, not a new
interpretation of the original point-indexed constitutive margin.
The same initial law on each side is used for baseline and intervention.
Every member of the declared nonempty domain receives both witnesses. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace PermanssonResearch.Quotient.DiscountedLawFamilyMargin
open PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.Probability
open PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch
set_option autoImplicit false

structure LawComparisonFamily (I Y Z : Type*) [MeasurableSpace Y] [MeasurableSpace Z] where
  members : Set I
  nonempty : members.Nonempty
  fine : I → ProbabilityMeasure Y
  coarse : I → ProbabilityMeasure Z

variable {I S X A Sb Xb Ab : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]
variable [MeasurableSpace Sb] [MeasurableSpace Xb] [MeasurableSpace Ab]

noncomputable def fineValue
    (Qc : TypeRespectingStateCompression S X Sb Xb) (M : StrategicWorldModel S X A)
    (μ : ProbabilityMeasure (JointState S X)) (β : ℝ)
    (g : ℕ → JointState Sb Xb → ℝ) : ℝ :=
  ∫ w, summablePathScore (fun n => (1-β)*β^n) (fun n w => g n (w n)) w
    ∂((M.pathLaw μ.toMeasure).map Qc.pathMap)

noncomputable def coarseValue
    (Mbar : StrategicWorldModel Sb Xb Ab)
    (ν : ProbabilityMeasure (JointState Sb Xb)) (β : ℝ)
    (g : ℕ → JointState Sb Xb → ℝ) : ℝ :=
  ∫ w, summablePathScore (fun n => (1-β)*β^n) (fun n w => g n (w n)) w
    ∂(Mbar.pathLaw ν.toMeasure)

noncomputable def lawEffect {J : Type*} (base treated : J → ℝ) (i : J) : ℝ :=
  dist (base i) (treated i)

noncomputable def lawMargin {J : Type*} (domain : Set J) (base treated : J → ℝ) : ℝ :=
  sInf (lawEffect base treated '' domain)

theorem law_effect_nonneg {J : Type*} (base treated : J → ℝ) (i : J) :
    0 ≤ lawEffect base treated i := dist_nonneg

theorem law_margin_le_member {J : Type*} (domain : Set J)
    (base treated : J → ℝ) {i : J} (hi : i ∈ domain) :
    lawMargin domain base treated ≤ lawEffect base treated i := by
  unfold lawMargin
  refine csInf_le ?_ ⟨i, hi, rfl⟩
  refine ⟨0, ?_⟩
  rintro r ⟨j, _, rfl⟩
  exact law_effect_nonneg base treated j

theorem law_margin_abs_le_of_uniform {J : Type*}
    (domain : Set J) (hne : domain.Nonempty)
    (f0 fJ c0 cJ : J → ℝ) (B0 BJ : ℝ)
    (h0 : ∀ i ∈ domain, |f0 i-c0 i| ≤ B0)
    (hJ : ∀ i ∈ domain, |fJ i-cJ i| ≤ BJ) :
    |lawMargin domain f0 fJ-lawMargin domain c0 cJ| ≤ B0+BJ := by
  unfold lawMargin
  apply PermanssonLean.RegimeSpecification.abs_sInf_image_sub_sInf_image_le_of_uniform
    domain hne (lawEffect f0 fJ) (lawEffect c0 cJ)
    (fun i _ => law_effect_nonneg f0 fJ i) (fun i _ => law_effect_nonneg c0 cJ i)
  intro i hi
  have hd := dist_dist_dist_le (f0 i) (fJ i) (c0 i) (cJ i)
  have he : dist (f0 i) (c0 i) + dist (fJ i) (cJ i) ≤ B0+BJ := by
    simpa only [Real.dist_eq] using add_le_add (h0 i hi) (hJ i hi)
  simpa only [lawEffect, Real.dist_eq] using hd.trans he

/-- All four values are actual canonical expectations for the admitted
intervention and baseline on each side. Uniform bounds cannot be replaced
by an estimate on a selected subset or a single shared witness. -/
theorem actual_canonical_law_family_margin
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    {M : StrategicWorldModel S X A} {Mbar : StrategicWorldModel Sb Xb Ab}
    {Component ComponentBar : Type*}
    {F : InterventionFamily M Component} {Fbar : InterventionFamily Mbar ComponentBar}
    (J : AdmissibleStrategicIntervention F) (Jbar : AdmissibleStrategicIntervention Fbar)
    (D : LawComparisonFamily I (JointState S X) (JointState Sb Xb))
    (W0 : ∀ i ∈ D.members, InitialWitness Qc M Mbar (D.fine i).toMeasure (D.coarse i).toMeasure)
    (WJ : ∀ i ∈ D.members, InitialWitness Qc J.intervention.apply
      Jbar.intervention.apply (D.fine i).toMeasure (D.coarse i).toMeasure)
    (β : ℝ) (g : ℕ → JointState Sb Xb → ℝ)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n z, 0 ≤ g n z)
    (hg1 : ∀ n z, g n z ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (B0 BJ : ℝ)
    (h0 : ∀ i (hi : i ∈ D.members), initialBudget β (W0 i hi).epsilon (W0 i hi).rows.eta ≤ B0)
    (hJ : ∀ i (hi : i ∈ D.members), initialBudget β (WJ i hi).epsilon (WJ i hi).rows.eta ≤ BJ) :
    |lawMargin D.members (fun i => fineValue Qc M (D.fine i) β g)
          (fun i => fineValue Qc J.intervention.apply (D.fine i) β g) -
      lawMargin D.members (fun i => coarseValue Mbar (D.coarse i) β g)
          (fun i => coarseValue Jbar.intervention.apply (D.coarse i) β g)| ≤ B0+BJ := by
  apply law_margin_abs_le_of_uniform D.members D.nonempty _ _ _ _ B0 BJ
  · intro i hi
    have h := initial_witness_output Qc M Mbar
      (D.fine i).toMeasure (D.coarse i).toMeasure (W0 i hi) g hg hg0 hg1 hβ0 hβ1
    exact h.trans (h0 i hi)
  · intro i hi
    have h := initial_witness_output Qc J.intervention.apply Jbar.intervention.apply
      (D.fine i).toMeasure (D.coarse i).toMeasure (WJ i hi) g hg hg0 hg1 hβ0 hβ1
    exact h.trans (hJ i hi)

end PermanssonResearch.Quotient.DiscountedLawFamilyMargin
