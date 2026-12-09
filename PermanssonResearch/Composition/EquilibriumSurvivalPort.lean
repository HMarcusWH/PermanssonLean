import PermanssonResearch.Composition.FinitePrimitiveSurvival
import PermanssonResearch.Composition.EquilibriumTransportBinding
import PermanssonResearch.Composition.SemanticCompatibility

namespace PermanssonResearch.Composition.EquilibriumTransport
open PermanssonLean PermanssonLean.RegimeSpecification PermanssonResearch
open ApplicationBridge EquilibriumTransportReceipt FinitePrimitiveSurvival
open ConstitutiveQuasi MeasureTheory
open scoped ENNReal
set_option autoImplicit false
variable {ns nx na m n : ℕ}

noncomputable def score (Q : Finset (State ns nx)) (T : ℕ) : FinitePathProperty (State ns nx) T where
  score := (prefixSurvivalSet (specification Q) T).indicator (fun _ => (1:ℝ))
  measurable_score := measurable_const.indicator (measurableSet_prefixSurvivalSet _ _)
  score_nonneg := by intro w; by_cases h : w ∈ prefixSurvivalSet (specification Q) T <;> simp [Set.indicator, h]
  score_le_one := by intro w; by_cases h : w ∈ prefixSurvivalSet (specification Q) T <;> simp [Set.indicator, h]

theorem score_law (Q : Finset (State ns nx)) (T : ℕ)
    (law : ProbabilityMeasure (ℕ → State ns nx)) :
    (score Q T).toRegimeProperty T law =
      (law.toMeasure (survivesThroughSet (specification Q) T)).toReal := by
  rw [survivesThroughSet_eq_preimage_prefix]
  change (∫ w, (prefixSurvivalSet (specification Q) T).indicator (fun _ => (1:ℝ))
      (Preorder.frestrictLe T w) ∂law.toMeasure) = _
  have eq : (fun w : ℕ → State ns nx => (prefixSurvivalSet (specification Q) T).indicator
    (fun _ => (1:ℝ)) (Preorder.frestrictLe T w)) =
    (Preorder.frestrictLe T ⁻¹' prefixSurvivalSet (specification Q) T).indicator (fun _ => (1:ℝ)) := by
    funext w
    by_cases h : Preorder.frestrictLe T w ∈ prefixSurvivalSet (specification Q) T <;> simp [Set.indicator,h]
  rw [eq]
  exact integral_indicator_one ((measurableSet_prefixSurvivalSet _ _).preimage (Preorder.measurable_frestrictLe T))

def effect (w v : FiniteWorldInput ns nx na) (ok : w.feasible = v.feasible)
    (Q : Finset (State ns nx)) (T : ℕ) (y : State ns nx) : ℚ :=
  |survive w Q T y - survive (replaceAction w v ok) Q T y|

theorem actual_effect (w v : FiniteWorldInput ns nx na) (ok : w.feasible = v.feasible)
    (Q : Finset (State ns nx)) (T : ℕ) (y : State ns nx) :
    constitutiveEffect (model w) ((score Q T).toRegimeProperty T) (treatment w v) y =
      (effect w v ok Q T y : ℝ) := by
  unfold constitutiveEffect baselinePropertyValue intervenedPropertyValue
  rw [score_law, score_law, Real.dist_eq]
  change |(survivalProbability (model w) (specification Q) y T).toReal -
    (survivalProbability (model (replaceAction w v ok)) (specification Q) y T).toReal| = _
  rw [actual_value, actual_value]
  simp [effect, ENNReal.toReal_ofReal (show 0 ≤ (survive w Q T y : ℝ) by exact_mod_cast survive_nonneg w Q T y),
    ENNReal.toReal_ofReal (show 0 ≤ (survive (replaceAction w v ok) Q T y : ℝ) by
      exact_mod_cast survive_nonneg (replaceAction w v ok) Q T y)]

noncomputable def domain (w : FiniteWorldInput ns nx na) (C : Finset (State ns nx))
    (x y : State ns nx) (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    ConstitutiveComparisonSet (model w) (specification C) where
  states := C
  states_measurable := MeasurableSet.of_discrete
  states_subset_basin := Set.Subset.rfl
  pathLawNontrivial := ⟨x,hx,y,hy,pointStarted_pathLaw_ne_of_ne _ hne⟩

/-- Literal finite reference margin and two checked prefix losses imply a
lower bound on the actual approximate margin over every declared start. -/
theorem receive (r : Receipt ns nx m n) (hc : decide (Checks r) = true)
    (C Q : Finset (State ns nx)) (T : ℕ) (x y : State ns nx)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) (margin : ℚ)
    (hm : ∀ s ∈ C, margin ≤ effect r.refBase r.refAction r.referenceFeasible Q T s) :
    (margin : ℝ) - ((prefixLoss r.baseErrors T : ℝ) + (prefixLoss r.treatedErrors T : ℝ)) ≤
      constitutiveMargin (model r.approxBase) (specification C) _
        ((score Q T).toRegimeProperty T)
        ((pair r.refBase r.refAction r.approxBase r.approxAction).comparisonSet _ (domain r.refBase C x y hx hy hne))
        (treatment r.approxBase r.approxAction) := by
  let B := domain r.refBase C x y hx hy hne
  have ref : (margin : ℝ) ≤ constitutiveMargin (model r.refBase) (specification C) _
      ((score Q T).toRegimeProperty T) B (treatment r.refBase r.refAction) := by
    unfold constitutiveMargin
    refine le_csInf ?_ ?_
    · exact ⟨_,x,hx,rfl⟩
    · rintro a ⟨s,hs,rfl⟩
      rw [actual_effect _ _ r.referenceFeasible]
      exact_mod_cast hm s hs
  exact (sub_le_sub_right ref _).trans
    (checked_equilibrium_transport r hc (specification C) B T (score Q T)).2.2

structure Subject (ns nx m n : ℕ) where
  rows : Receipt ns nx m n
  comparison : Finset (State ns nx)
  property : Finset (State ns nx)
  horizon : ℕ
  first : State ns nx
  second : State ns nx
  first_mem : first ∈ comparison
  second_mem : second ∈ comparison
  two_starts : first ≠ second
  referenceMargin : ℚ

def Premises (s : Subject ns nx m n) : Prop :=
  Checks s.rows ∧ ∀ z ∈ s.comparison, s.referenceMargin ≤
    effect s.rows.refBase s.rows.refAction s.rows.referenceFeasible s.property s.horizon z

instance (s : Subject ns nx m n) : Decidable (Premises s) := by
  unfold Premises
  infer_instance

def Guarantee (s : Subject ns nx m n) : Prop :=
  (s.referenceMargin : ℝ) - ((prefixLoss s.rows.baseErrors s.horizon : ℝ) +
    (prefixLoss s.rows.treatedErrors s.horizon : ℝ)) ≤
  constitutiveMargin (model s.rows.approxBase) (specification s.comparison) _
    ((score s.property s.horizon).toRegimeProperty s.horizon)
    ((pair s.rows.refBase s.rows.refAction s.rows.approxBase s.rows.approxAction).comparisonSet _
      (domain s.rows.refBase s.comparison s.first s.second s.first_mem s.second_mem s.two_starts))
    (treatment s.rows.approxBase s.rows.approxAction)

theorem r6Edge (s : Subject ns nx m n) :
    ExactLink (⟨s,Premises⟩ : Judgement _) ⟨s,Guarantee⟩ where
  sameSubject := rfl
  entails d h := receive d.rows (decide_eq_true h.1) d.comparison d.property d.horizon
    d.first d.second d.first_mem d.second_mem d.two_starts d.referenceMargin h.2

theorem checked_port (s : Subject ns nx m n) (h : decide (Premises s) = true) : Guarantee s :=
  (exactLink_transport (r6Edge s)).implication (show Premises s from of_decide_eq_true h)

end PermanssonResearch.Composition.EquilibriumTransport
