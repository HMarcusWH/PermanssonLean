import PermanssonResearch.Quotient.DiscountedLawFamilyMargin
import PermanssonResearch.Quotient.DiscountedCanonicalMarginClosure

/-! M-06: explicit specialization to the frozen point-started property.
No arbitrary mixed law can be substituted for an original Dirac start. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace PermanssonResearch.Quotient.DiscountedInitialMarginTransport
open PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch
open PermanssonResearch.Quotient.DiscountedLawFamilyMargin
open PermanssonResearch.Quotient.DiscountedOriginalMargin
open PermanssonResearch.Quotient.DiscountedCanonicalMarginClosure
set_option autoImplicit false

variable {S X A Sb Xb Ab H Hb : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]
variable [MeasurableSpace Sb] [MeasurableSpace Xb] [MeasurableSpace Ab]
variable [MeasurableSpace H] [MeasurableSpace Hb]
variable [MeasurableSingletonClass (JointState S X)]
variable [MeasurableSingletonClass (JointState Sb Xb)]

noncomputable def diracLawFamily
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (domain : Set (JointState S X)) (hne : domain.Nonempty) :
    LawComparisonFamily (JointState S X) (JointState S X) (JointState Sb Xb) where
  members := domain
  nonempty := hne
  fine := fun y => ⟨Measure.dirac y, inferInstance⟩
  coarse := fun y => ⟨Measure.dirac (Qc.stateMap y), inferInstance⟩

noncomputable def initialWitnessOfPoint
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (M : StrategicWorldModel S X A) (Mbar : StrategicWorldModel Sb Xb Ab)
    (W : PointWitness Qc M Mbar) (y : JointState S X) :
    InitialWitness Qc M Mbar (Measure.dirac y) (Measure.dirac (Qc.stateMap y)) where
  rows := W
  common := Measure.dirac y
  fine_domination := le_rfl
  coarse_domination := le_of_eq (Measure.map_dirac' Qc.stateMap_measurable y)
  epsilon := 0
  epsilon_nonneg := le_rfl
  epsilon_le_one := zero_le_one
  initial_mass := by simp

theorem point_initial_budget_eq
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (M : StrategicWorldModel S X A) (Mbar : StrategicWorldModel Sb Xb Ab)
    (W : PointWitness Qc M Mbar) (y : JointState S X) (β : ℝ) :
    initialBudget β (initialWitnessOfPoint Qc M Mbar W y).epsilon
      (initialWitnessOfPoint Qc M Mbar W y).rows.eta =
      ∑' n, (1-β)*β^n*(1-PermanssonResearch.Probability.DependentHistory.retained W.eta n) := by
  exact initialBudget_full_initial β W.eta

theorem fine_dirac_margin_eq
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (M : StrategicWorldModel S X A) (spec : RegimeSpecification (JointState S X) H)
    {Component : Type*} (F : InterventionFamily M Component)
    (B₁ : ConstitutiveComparisonSet M spec) (J : AdmissibleStrategicIntervention F)
    (β : ℝ) (g : ℕ → JointState Sb Xb → ℝ) :
    lawMargin (diracLawFamily Qc B₁.states B₁.states_nonempty).members
      (fun y => fineValue Qc M ((diracLawFamily Qc B₁.states B₁.states_nonempty).fine y) β g)
      (fun y => fineValue Qc J.intervention.apply ((diracLawFamily Qc B₁.states B₁.states_nonempty).fine y) β g) =
      constitutiveMargin M spec F (projectedDiscountedProperty Qc β g) B₁ J := by
  rfl

theorem coarse_dirac_margin_eq
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (Mbar : StrategicWorldModel Sb Xb Ab) (specBar : RegimeSpecification (JointState Sb Xb) Hb)
    {ComponentBar : Type*} (Fbar : InterventionFamily Mbar ComponentBar)
    (Bbar₁ : ConstitutiveComparisonSet Mbar specBar)
    (domain : Set (JointState S X)) (hne : domain.Nonempty)
    (hB : Bbar₁.states = Qc.stateMap '' domain)
    (Jbar : AdmissibleStrategicIntervention Fbar)
    (β : ℝ) (g : ℕ → JointState Sb Xb → ℝ) :
    lawMargin (diracLawFamily Qc domain hne).members
      (fun y => coarseValue Mbar ((diracLawFamily Qc domain hne).coarse y) β g)
      (fun y => coarseValue Jbar.intervention.apply ((diracLawFamily Qc domain hne).coarse y) β g) =
      constitutiveMargin Mbar specBar Fbar (discountedWholePathProperty β g) Bbar₁ Jbar := by
  unfold lawMargin constitutiveMargin
  rw [hB, ← Set.image_comp] <;> rfl

/-- Recover exactly the original full comparison domain with its quotient
image, not an infimum over arbitrary initial laws. -/
theorem actual_canonical_initial_margin_dirac_specialization
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    {M : StrategicWorldModel S X A} {Mbar : StrategicWorldModel Sb Xb Ab}
    (spec : RegimeSpecification (JointState S X) H)
    (specBar : RegimeSpecification (JointState Sb Xb) Hb)
    {Component ComponentBar : Type*}
    (F : InterventionFamily M Component) (Fbar : InterventionFamily Mbar ComponentBar)
    (B₁ : ConstitutiveComparisonSet M spec) (Bbar₁ : ConstitutiveComparisonSet Mbar specBar)
    (hB : Bbar₁.states = Qc.stateMap '' B₁.states)
    (J : AdmissibleStrategicIntervention F) (Jbar : AdmissibleStrategicIntervention Fbar)
    (W0 : ∀ y ∈ B₁.states, PointWitness Qc M Mbar)
    (WJ : ∀ y ∈ B₁.states, PointWitness Qc J.intervention.apply Jbar.intervention.apply)
    (β : ℝ) (g : ℕ → JointState Sb Xb → ℝ)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n z, 0 ≤ g n z)
    (hg1 : ∀ n z, g n z ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (B0 BJ : ℝ)
    (h0 : ∀ y (hy : y ∈ B₁.states),
      (∑' n, (1-β)*β^n*(1-PermanssonResearch.Probability.DependentHistory.retained (W0 y hy).eta n)) ≤ B0)
    (hJ : ∀ y (hy : y ∈ B₁.states),
      (∑' n, (1-β)*β^n*(1-PermanssonResearch.Probability.DependentHistory.retained (WJ y hy).eta n)) ≤ BJ) :
    |constitutiveMargin M spec F (projectedDiscountedProperty Qc β g) B₁ J -
      constitutiveMargin Mbar specBar Fbar (discountedWholePathProperty β g) Bbar₁ Jbar| ≤ B0+BJ := by
  let D := diracLawFamily Qc B₁.states B₁.states_nonempty
  let L0 : ∀ y ∈ D.members, InitialWitness Qc M Mbar
      (D.fine y).toMeasure (D.coarse y).toMeasure :=
    fun y hy => initialWitnessOfPoint Qc M Mbar (W0 y hy) y
  let LJ : ∀ y ∈ D.members, InitialWitness Qc J.intervention.apply Jbar.intervention.apply
      (D.fine y).toMeasure (D.coarse y).toMeasure :=
    fun y hy => initialWitnessOfPoint Qc J.intervention.apply Jbar.intervention.apply (WJ y hy) y
  have hh0 : ∀ y (hy : y ∈ D.members), initialBudget β (L0 y hy).epsilon (L0 y hy).rows.eta ≤ B0 := by
    intro y hy
    exact (le_of_eq (point_initial_budget_eq Qc M Mbar (W0 y hy) y β)).trans (h0 y hy)
  have hhJ : ∀ y (hy : y ∈ D.members), initialBudget β (LJ y hy).epsilon (LJ y hy).rows.eta ≤ BJ := by
    intro y hy
    exact (le_of_eq (point_initial_budget_eq Qc J.intervention.apply Jbar.intervention.apply
      (WJ y hy) y β)).trans (hJ y hy)
  have hh := actual_canonical_law_family_margin Qc J Jbar D L0 LJ β g
    hg hg0 hg1 hβ0 hβ1 B0 BJ hh0 hhJ
  have hf := fine_dirac_margin_eq Qc M spec F B₁ J β g
  have hc := coarse_dirac_margin_eq Qc Mbar specBar Fbar Bbar₁ B₁.states
    B₁.states_nonempty hB Jbar β g
  dsimp only [D] at hh
  rw [hf, hc] at hh
  exact hh

end PermanssonResearch.Quotient.DiscountedInitialMarginTransport
