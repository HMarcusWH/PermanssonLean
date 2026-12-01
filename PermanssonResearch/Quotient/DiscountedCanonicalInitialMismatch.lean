import PermanssonResearch.Quotient.DiscountedCanonicalSourceWitness
import PermanssonResearch.Quotient.DiscountedCanonicalMarginClosure
import PermanssonResearch.Probability.DiscountedInitialBudget

/-! M-06 / later Q1a. The actual canonical path laws are retained. The initial
common witness need not have mass one. The state-marginal score interface
does not certify full-prefix or marked-history transport. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch
open PermanssonLean
open PermanssonResearch.Probability
open PermanssonResearch.Probability.DependentHistory
open PermanssonResearch.Quotient.DiscountedCanonicalBridge
open PermanssonResearch.Quotient.DiscountedProjected
set_option autoImplicit false

variable {S X A Sb Xb Ab : Type*}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]
variable [MeasurableSpace Sb] [MeasurableSpace Xb] [MeasurableSpace Ab]

/-- Additive actual-source adapter. Domination, rather than a probability
instance on ξ, supplies finiteness in the existing generic proof. -/
theorem canonical_initial_mismatch_output_error
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (M : StrategicWorldModel S X A)
    (Mbar : StrategicWorldModel Sb Xb Ab)
    (μ ξ : Measure (JointState S X)) [IsProbabilityMeasure μ]
    (ν : Measure (JointState Sb Xb)) [IsProbabilityMeasure ν]
    (R : Kernel (JointState S X) (JointState S X)) [IsFiniteKernel R]
    (hξμ : ξ ≤ μ)
    (hξν : ξ.map Qc.stateMap ≤ ν)
    (hRK : R ≤ M.inducedKernel)
    (hproj : R.map Qc.stateMap ≤
      Mbar.inducedKernel.comap Qc.stateMap Qc.stateMap_measurable)
    (η : ℕ → ℝ) (hη0 : ∀ n, 0 ≤ η n) (hη1 : ∀ n, η n ≤ 1)
    (hmass : ∀ n y, ENNReal.ofReal (1-η n) ≤ R y Set.univ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hξmass : ENNReal.ofReal (1-ε) ≤ ξ Set.univ)
    (g : ℕ → JointState Sb Xb → ℝ)
    (hg : ∀ n, Measurable (g n))
    (hg0 : ∀ n y, 0 ≤ g n y)
    (hg1 : ∀ n y, g n y ≤ 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    |(∫ w, summablePathScore (fun n => (1-β)*β^n)
           (fun n w => g n (w n)) w
           ∂((M.pathLaw μ).map Qc.pathMap)) -
      ∫ w, summablePathScore (fun n => (1-β)*β^n)
           (fun n w => g n (w n)) w ∂(Mbar.pathLaw ν)| ≤
      ∑' n, (1-β)*β^n*(1-(1-ε)*retained η n) := by
  letI : IsMarkovKernel M.inducedKernel :=
    StrategicWorldModel.inducedKernel_isMarkov M
  letI : IsMarkovKernel Mbar.inducedKernel :=
    StrategicWorldModel.inducedKernel_isMarkov Mbar
  have hbase (n : ℕ) :
      (M.pathLaw μ).map (fun w => w n) =
      evolution μ (fun _ => M.inducedKernel) n :=
    canonical_nth_marginal_eq_evolution M μ n
  have htarget (n : ℕ) :
      (Mbar.pathLaw ν).map (fun w => w n) =
      evolution ν (fun _ => Mbar.inducedKernel) n :=
    canonical_nth_marginal_eq_evolution Mbar ν n
  have h := discounted_projected_output_error
    (M.pathLaw μ) (Mbar.pathLaw ν) μ ξ ν
    (fun _ => M.inducedKernel) (fun _ => R)
    (fun _ => Mbar.inducedKernel)
    (fun _ => Qc.stateMap) (fun _ => Qc.stateMap_measurable)
    hξμ hξν (fun _ => hRK) (fun _ => hproj)
    η hη0 hη1 hmass hε0 hε1 hξmass
    hbase htarget g hg hg0 hg1 hβ0 hβ1
  have hmap :
      (DiscountedProjected.projectedPath (fun _ : ℕ => Qc.stateMap) :
        (ℕ → JointState S X) → (ℕ → JointState Sb Xb)) = Qc.pathMap := by
    funext w n
    rfl
  rw [hmap] at h
  exact h


/-- The exact projected canonical coordinate law, with time zero included. -/
theorem canonical_projected_marginal
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (M : StrategicWorldModel S X A)
    (μ : Measure (JointState S X)) [IsProbabilityMeasure μ] (n : ℕ) :
    ((M.pathLaw μ).map Qc.pathMap).map (fun w => w n) =
      (evolution μ (fun _ => M.inducedKernel) n).map Qc.stateMap := by
  letI : IsMarkovKernel M.inducedKernel := StrategicWorldModel.inducedKernel_isMarkov M
  have he : Measurable (fun w : ℕ → JointState Sb Xb => w n) :=
    measurable_pi_apply n
  have hf : Measurable (fun w : ℕ → JointState S X => w n) :=
    measurable_pi_apply n
  calc
    _ = ((M.pathLaw μ).map (fun w => w n)).map Qc.stateMap := by
      rw [Measure.map_map he Qc.pathMap_measurable,
        Measure.map_map Qc.stateMap_measurable hf] <;> rfl
    _ = _ := by rw [canonical_nth_marginal_eq_evolution M μ n]

theorem canonical_initial_mismatch_marginal_tv
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (M : StrategicWorldModel S X A) (Mbar : StrategicWorldModel Sb Xb Ab)
    (μ ξ : Measure (JointState S X)) [IsProbabilityMeasure μ]
    (ν : Measure (JointState Sb Xb)) [IsProbabilityMeasure ν]
    (R : Kernel (JointState S X) (JointState S X)) [IsFiniteKernel R]
    (hξμ : ξ ≤ μ) (hξν : ξ.map Qc.stateMap ≤ ν)
    (hRK : R ≤ M.inducedKernel)
    (hproj : R.map Qc.stateMap ≤
      Mbar.inducedKernel.comap Qc.stateMap Qc.stateMap_measurable)
    (η : ℕ → ℝ) (hη1 : ∀ n, η n ≤ 1)
    (hmass : ∀ n y, ENNReal.ofReal (1-η n) ≤ R y Set.univ)
    {ε : ℝ} (hε1 : ε ≤ 1)
    (hξmass : ENNReal.ofReal (1-ε) ≤ ξ Set.univ) (n : ℕ) :
    PermanssonLean.ProbabilitySupport.eventTotalVariation
      (((M.pathLaw μ).map Qc.pathMap).map (fun w => w n))
      ((Mbar.pathLaw ν).map (fun w => w n)) ≤ 1-(1-ε)*retained η n := by
  letI : IsMarkovKernel M.inducedKernel := StrategicWorldModel.inducedKernel_isMarkov M
  letI : IsMarkovKernel Mbar.inducedKernel := StrategicWorldModel.inducedKernel_isMarkov Mbar
  rw [canonical_projected_marginal Qc M μ n,
    canonical_nth_marginal_eq_evolution Mbar ν n]
  exact PermanssonResearch.Quotient.NonstationaryProjected.projected_evolution_tv_le_product
    μ ξ ν (fun _ => M.inducedKernel) (fun _ => R) (fun _ => Mbar.inducedKernel)
    (fun _ => Qc.stateMap) (fun _ => Qc.stateMap_measurable)
    hξμ hξν (fun _ => hRK) (fun _ => hproj) η hη1 hmass hε1 hξmass n

noncomputable def initialBudget (β ε : ℝ) (η : ℕ → ℝ) : ℝ :=
  ∑' n, (1-β)*β^n*(1-(1-ε)*retained η n)

theorem initialBudget_constant {β ε η : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    initialBudget β ε (fun _ => η) =
      1-(1-ε)*(1-β)/(1-β*(1-η)) := by
  unfold initialBudget
  simp only [retained, Finset.prod_const, Finset.card_range]
  exact discounted_geometric_budget_initial hβ0 hβ1 hη0 hη1

theorem initialBudget_zero_rows {β ε : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    initialBudget β ε (fun _ => 0) = ε := by
  unfold initialBudget
  simp only [retained, Finset.prod_const, Finset.card_range]
  exact zero_row_defect_retains_initial_budget hβ0 hβ1

theorem initialBudget_zero_discount (ε : ℝ) (η : ℕ → ℝ) :
    initialBudget 0 ε η = ε := by
  unfold initialBudget
  rw [tsum_eq_single 0]
  · simp [retained]
  · intro n hn
    simp [zero_pow hn]

theorem initialBudget_full_initial (β : ℝ) (η : ℕ → ℝ) :
    initialBudget β 0 η = ∑' n, (1-β)*β^n*(1-retained η n) := by
  simp [initialBudget]

theorem initialBudget_zero_common {β : ℝ} (η : ℕ → ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    initialBudget β 1 η = 1 := by
  simp only [initialBudget, sub_self, zero_mul, sub_zero, mul_one]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hβ0 hβ1]
  field_simp [ne_of_gt (sub_pos.mpr hβ1)] <;> ring

/-- A common-mass witness tied to the exact pair of initial probability laws
and the actual pair of models. The existing PointWitness is used solely as
the all-row certificate: its fields impose no point-start restriction. -/
structure InitialWitness
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (M : StrategicWorldModel S X A) (Mbar : StrategicWorldModel Sb Xb Ab)
    (μ : Measure (JointState S X)) (ν : Measure (JointState Sb Xb)) where
  rows : PermanssonResearch.Quotient.DiscountedCanonicalMarginClosure.PointWitness Qc M Mbar
  common : Measure (JointState S X)
  fine_domination : common ≤ μ
  coarse_domination : common.map Qc.stateMap ≤ ν
  epsilon : ℝ
  epsilon_nonneg : 0 ≤ epsilon
  epsilon_le_one : epsilon ≤ 1
  initial_mass : ENNReal.ofReal (1-epsilon) ≤ common Set.univ

theorem initial_witness_output
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (M : StrategicWorldModel S X A) (Mbar : StrategicWorldModel Sb Xb Ab)
    (μ : Measure (JointState S X)) [IsProbabilityMeasure μ]
    (ν : Measure (JointState Sb Xb)) [IsProbabilityMeasure ν]
    (W : InitialWitness Qc M Mbar μ ν)
    (g : ℕ → JointState Sb Xb → ℝ)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n z, 0 ≤ g n z)
    (hg1 : ∀ n z, g n z ≤ 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    |(∫ w, summablePathScore (fun n => (1-β)*β^n)
        (fun n w => g n (w n)) w ∂((M.pathLaw μ).map Qc.pathMap)) -
      ∫ w, summablePathScore (fun n => (1-β)*β^n)
        (fun n w => g n (w n)) w ∂(Mbar.pathLaw ν)| ≤
      initialBudget β W.epsilon W.rows.eta := by
  letI : IsFiniteKernel W.rows.R := W.rows.R_finite
  exact canonical_initial_mismatch_output_error Qc M Mbar μ W.common ν W.rows.R
    W.fine_domination W.coarse_domination W.rows.R_sub W.rows.R_projected
    W.rows.eta W.rows.eta_nonneg W.rows.eta_le_one W.rows.retention
    W.epsilon_nonneg W.epsilon_le_one W.initial_mass g hg hg0 hg1 hβ0 hβ1

theorem initial_witness_constant_output
    (Qc : TypeRespectingStateCompression S X Sb Xb)
    (M : StrategicWorldModel S X A) (Mbar : StrategicWorldModel Sb Xb Ab)
    (μ : Measure (JointState S X)) [IsProbabilityMeasure μ]
    (ν : Measure (JointState Sb Xb)) [IsProbabilityMeasure ν]
    (W : InitialWitness Qc M Mbar μ ν)
    (η : ℝ) (hη : W.rows.eta = fun _ => η)
    (g : ℕ → JointState Sb Xb → ℝ)
    (hg : ∀ n, Measurable (g n)) (hg0 : ∀ n z, 0 ≤ g n z)
    (hg1 : ∀ n z, g n z ≤ 1) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    |(∫ w, summablePathScore (fun n => (1-β)*β^n)
        (fun n w => g n (w n)) w ∂((M.pathLaw μ).map Qc.pathMap)) -
      ∫ w, summablePathScore (fun n => (1-β)*β^n)
        (fun n w => g n (w n)) w ∂(Mbar.pathLaw ν)| ≤
      1-(1-W.epsilon)*(1-β)/(1-β*(1-η)) := by
  have h := initial_witness_output Qc M Mbar μ ν W g hg hg0 hg1 hβ0 hβ1
  have hη0 : 0 ≤ η := by
    have hh := W.rows.eta_nonneg 0
    rw [hη] at hh
    exact hh
  have hη1 : η ≤ 1 := by
    have hh := W.rows.eta_le_one 0
    rw [hη] at hh
    exact hh
  rw [hη, initialBudget_constant hβ0 hβ1 hη0 hη1] at h
  exact h

end PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch
