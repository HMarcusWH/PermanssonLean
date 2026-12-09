import PermanssonResearch.PartialObservation.BeliefPathCorrespondence
import PermanssonResearch.ReverseSolver.BeliefMonitor
import PermanssonResearch.ApplicationBridge.BeliefTreeReceipt

/-! The finite after-transition provider's actual kernel and its explicit posterior agree with
the general construction on their observable law, including models augmented with monitors. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PermanssonResearch.PartialObservation.Finite
open PermanssonResearch.ReverseSolver.Belief
noncomputable section

variable {Z C O : Type*} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]

def law (b : Distribution Z) : PartialObservation.Belief Z := ⟨b.pmf.toMeasure, inferInstance⟩

def row {D : Type*} [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
    (f : D → Distribution Z) : Kernel D Z := ⟨fun d => (f d).pmf.toMeasure, measurable_of_countable _⟩

instance {D : Type*} [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
    (f : D → Distribution Z) : IsMarkovKernel (row f) := ⟨fun d => inferInstanceAs (IsProbabilityMeasure (f d).pmf.toMeasure)⟩

variable (M : Model Z C O)

abbrev transition (t : ℕ) := row fun p : C × Z => M.transition t p.2 p.1
abbrev sensor (t : ℕ) := row fun p : C × Z => M.observation t p.2 p.1

theorem marked_atom (t : ℕ) (c : C) (y z : Z) (o : O) :
    markedStep (transition M t) (sensor M t) (c,y) ({o} ×ˢ {z}) =
    ENNReal.ofReal ((M.observation t z c).weight o) * ENNReal.ofReal ((M.transition t y c).weight z) := by
  classical
  have hs : MeasurableSet (({o} : Set O) ×ˢ ({z} : Set Z)) :=
    (measurableSet_singleton o).prod (measurableSet_singleton z)
  rw [markedStep, Kernel.comp_apply' _ _ _ hs, Kernel.lintegral_deterministic_prod _ _ _
    ((Kernel.prod (sensor M t) (Kernel.deterministic Prod.snd measurable_snd)).measurable_coe hs),
    lintegral_fintype]
  simp only [Kernel.prod_apply_prod,
    Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton z), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change ((M.observation t z c).pmf.toMeasure {o}) * ((M.transition t y c).pmf.toMeasure {z}) = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton o),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]
  rfl

theorem finite_joint (t : ℕ) (b : Distribution Z) (c : C) :
    joint (transition M t) (sensor M t) (law b,c) = (M.jointStep t b c).pmf.toMeasure := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨o,z⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), M.jointStep_atom,
      ← Set.singleton_prod_singleton, joint_apply _ _ _ _ ((measurableSet_singleton o).prod (measurableSet_singleton z))]
  simp only [lintegral_fintype, marked_atom]
  change ∑ y, _ * (b.pmf.toMeasure {y}) = _
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Distribution.pmf_apply]
  rw [ENNReal.ofReal_mul ((M.observation t z c).nonneg o),
    ENNReal.ofReal_sum_of_nonneg (fun y _ => mul_nonneg (b.nonneg y) ((M.transition t y c).nonneg z)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [ENNReal.ofReal_mul (b.nonneg y)]
  ac_rfl

def observationLaw (t : ℕ) (b : Distribution Z) (c : C) : Distribution O :=
  ⟨M.branchMass t b c, M.branchMass_nonneg t b c, M.branchMass_sum t b c⟩

omit [MeasurableSpace C] [MeasurableSingletonClass C] in
theorem finite_disintegration (t : ℕ) (b : Distribution Z) (c : C) :
    (observationLaw M t b c).pmf.toMeasure ⊗ₘ row (M.posterior t b c) =
      (M.jointStep t b c).pmf.toMeasure := by
  apply Measure.ext_of_singleton
  rintro ⟨o,z⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton o) (measurableSet_singleton z), lintegral_singleton]
  change ((M.posterior t b c o).pmf.toMeasure {z}) * ((observationLaw M t b c).pmf.toMeasure {o}) = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton o), mul_comm]
  change ENNReal.ofReal (M.branchMass t b c o) * ENNReal.ofReal ((M.posterior t b c o).weight z) =
    ENNReal.ofReal (M.numerator t b c o z)
  rw [← ENNReal.ofReal_mul (M.branchMass_nonneg t b c o), M.posterior_cancel]

theorem finite_posterior_ae [StandardBorelSpace Z] [Nonempty Z] (t : ℕ) (b : Distribution Z) (c : C) :
    let R := joint (transition M t) (sensor M t)
    ∀ᵐ o ∂(R.fst (law b,c)), posterior R ((law b,c),o) = law (M.posterior t b c o) := by
  let R := joint (transition M t) (sensor M t)
  let μ := (observationLaw M t b c).pmf.toMeasure
  let Q := row (M.posterior t b c)
  have he : R (law b,c) = μ ⊗ₘ Q := (finite_joint M t b c).trans (finite_disintegration M t b c).symm
  have hm : R.fst (law b,c) = μ := by
    change (R (law b,c)).fst = μ
    rw [he, Measure.fst_compProd]
  have hv := Kernel.condKernel_apply_eq_condKernel R (law b,c)
  have hm' : (R (law b,c)).fst = μ := hm
  have hq := eq_condKernel_of_measure_eq_compProd Q (show R (law b,c) = (R (law b,c)).fst ⊗ₘ Q by rw [hm']; exact he)
  change ∀ᵐ o ∂(R.fst (law b,c)), posterior R ((law b,c),o) = law (M.posterior t b c o)
  filter_upwards [hv, hq] with o h₁ h₂ using Subtype.ext (h₁.trans h₂.symm)

section ObserveFirst
open PermanssonResearch.ApplicationBridge
open BeliefTreeReceipt
variable {ns nx na no : ℕ} (m : RationalObservationInput ns nx na no) (b : RationalBelief ns nx)

/-- Initial observation is drawn at the prior state. The chronological dummy action at time
zero is eliminated exactly; no physical transition takes place here. -/
theorem observe_first_initial (c : Fin na) (o : Fin no) (z : Joint ns nx) :
    joint (transition (model m b) 0) (sensor (model m b) 0) (law (realPrior b), c) {(o,z)} =
      ENNReal.ofReal ((observe m b.weight o z : ℚ) : ℝ) := by
  rw [finite_joint, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Model.jointStep_atom]
  exact congrArg ENNReal.ofReal (congrFun (num_zero m b b.weight c o) z)

/-- At the next indices the same finite receiver uses the typed physical α/P/U transition
before drawing the observation, preserving the existing provider's time reindexing. -/
theorem observe_first_successor [NeZero na] (t : ℕ) (c : Fin na) (o : Fin no) (z : Joint ns nx) :
    joint (transition (model m b) (t+1)) (sensor (model m b) (t+1)) (law (realPrior b),c) {(o,z)} =
      ENNReal.ofReal ((observe m (BeliefTreeReceipt.advance m b.weight c) o z : ℚ) : ℝ) := by
  rw [finite_joint, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Model.jointStep_atom]
  exact congrArg ENNReal.ofReal (congrFun (num_succ m b b.weight t c o) z)
end ObserveFirst

end
end PermanssonResearch.PartialObservation.Finite
