import PermanssonResearch.ApplicationBridge.EquilibriumTransportReceipt
import PermanssonResearch.Composition.CapabilityContract

/-! R6 for finite rational games and action replacements. Both protocols use
the same component label. The world and update on each treated leg come from
its own baseline and the perturbed baseline may have different primitives. -/
namespace PermanssonResearch.Composition.EquilibriumTransport

open PermanssonLean PermanssonLean.RegimeSpecification PermanssonResearch MeasureTheory
open ApplicationBridge ApplicationBridge.EquilibriumTransportReceipt
open ApproxEquilibrium Perturbation ConstitutiveQuasi
set_option autoImplicit false
variable {ns nx na m n : ℕ}

def replaceAction (w v : FiniteWorldInput ns nx na) (ok : w.feasible = v.feasible) :
    FiniteWorldInput ns nx na :=
  { w with alpha := v.alpha, alpha_nonneg := v.alpha_nonneg, alpha_sum_one := v.alpha_sum_one,
           alpha_zero_of_infeasible := by rw [ok]; exact v.alpha_zero_of_infeasible }

noncomputable def family (w v : FiniteWorldInput ns nx na) :
    InterventionFamily (model w) Unit where
  targetOf _ := .actionSelection
  admissible _ k := k.kernel = (model v).generator.action

noncomputable def treatment (w v : FiniteWorldInput ns nx na) :
    AdmissibleStrategicIntervention (family w v) where
  intervention := ⟨(), ⟨(model v).generator.action, (model v).generator.action_isMarkov⟩⟩
  accepted := rfl
  strategic := InterventionTarget.isStrategic_actionSelection

noncomputable def pair (w j v k : FiniteWorldInput ns nx na) :
    PrimitiveModelPair (model w) (family w j) (treatment w j) where
  approximate := model v
  approximateFamily := family v k
  approximateIntervention := treatment v k
  component_eq := rfl
  target_eq := rfl

structure Receipt (ns nx m n : ℕ) where
  refBase : FiniteWorldInput ns nx (m*n)
  refAction : FiniteWorldInput ns nx (m*n)
  approxBase : FiniteWorldInput ns nx (m*n)
  approxAction : FiniteWorldInput ns nx (m*n)
  referenceFeasible : refBase.feasible = refAction.feasible
  approximateFeasible : approxBase.feasible = approxAction.feasible
  commonFeasible : refBase.feasible = approxBase.feasible
  rowPayoff : State ns nx → Fin m → Fin n → ℚ
  colPayoff : State ns nx → Fin n → Fin m → ℚ
  rowPolicy : State ns nx → Fin m → ℚ
  colPolicy : State ns nx → Fin n → ℚ
  epsilon : ℚ
  baseErrors : Errors
  treatedErrors : Errors

def HeldKernels (w v : FiniteWorldInput ns nx na) : Prop :=
  (∀ i z, worldRows w i z = worldRows v i z) ∧ (∀ i z, updateRows w i z = updateRows v i z)

instance (w v : FiniteWorldInput ns nx na) : Decidable (HeldKernels w v) := by
  unfold HeldKernels
  infer_instance

def Checks (r : Receipt ns nx m n) : Prop :=
  (∀ i, checkNash (r.rowPayoff i) (r.colPayoff i) (r.rowPolicy i) (r.colPolicy i) r.epsilon = true) ∧
  (∀ i a b, actionRows r.refBase i (finProdFinEquiv (a,b)) = r.rowPolicy i a * r.colPolicy i b) ∧
  Within r.refBase r.approxBase r.baseErrors ∧
  Within (replaceAction r.refBase r.refAction r.referenceFeasible)
    (replaceAction r.approxBase r.approxAction r.approximateFeasible) r.treatedErrors ∧
  HeldKernels r.refBase r.refAction ∧ HeldKernels r.approxBase r.approxAction

instance (r : Receipt ns nx m n) : Decidable (Checks r) := by
  unfold Checks
  infer_instance

noncomputable def protocolBounds (r : Receipt ns nx m n) (h : Checks r) :
    PrimitiveProtocolErrors _ _ _ (pair r.refBase r.refAction r.approxBase r.approxAction) where
  baseline := bounds _ _ _ h.2.2.1
  intervention := bounds _ _ _ h.2.2.2.1

def prefixLoss (e : Errors) (T : ℕ) : ℚ :=
  1 - ((1-e.action)*(1-e.physical)*(1-e.update))^T

theorem checked_equilibrium_transport {H : Type*} [MeasurableSpace H]
    (r : Receipt ns nx m n) (checked : decide (Checks r) = true)
    (spec : RegimeSpecification (State ns nx) H)
    (B : ConstitutiveComparisonSet (model r.refBase) spec)
    (T : ℕ) (f : FinitePathProperty (State ns nx) T) :
    (∀ i, ∃ hp : Simplex (r.rowPolicy i), ∃ hq : Simplex (r.colPolicy i),
      ApproxNash (fun a b => (r.rowPayoff i a b : ℝ)) (fun b a => (r.colPayoff i b a : ℝ))
        (realRow _ hp) (realRow _ hq) (r.epsilon : ℝ)) ∧
    (∀ i a b, actionRows r.refBase i (finProdFinEquiv (a,b)) = r.rowPolicy i a * r.colPolicy i b) ∧
    constitutiveMargin (model r.refBase) spec _ (f.toRegimeProperty T) B
        (treatment r.refBase r.refAction) -
        ((prefixLoss r.baseErrors T : ℝ) + (prefixLoss r.treatedErrors T : ℝ)) ≤
      constitutiveMargin (model r.approxBase) spec _ (f.toRegimeProperty T)
        ((pair r.refBase r.refAction r.approxBase r.approxAction).comparisonSet spec B)
        (treatment r.approxBase r.approxAction) := by
  have h := of_decide_eq_true checked
  refine ⟨fun i => EquilibriumReceipt.checked_profile _ _ _ _ _ (h.1 i), h.2.1, ?_⟩
  have loss (e : Errors) :
      ProbabilitySupport.geometricTVEnvelope
        (1 - (1 - (e.action : ℝ))*(1 - (e.physical : ℝ))*(1 - (e.update : ℝ))) T =
      (prefixLoss e T : ℝ) := by
    simp [prefixLoss, ProbabilitySupport.geometricTVEnvelope]
  have hb : (protocolBounds r h).baselineProductPrefixBudget T = (prefixLoss r.baseErrors T : ℝ) :=
    loss r.baseErrors
  have hj : (protocolBounds r h).interventionProductPrefixBudget T = (prefixLoss r.treatedErrors T : ℝ) :=
    loss r.treatedErrors
  rw [← hb, ← hj]
  exact primitive_product_constitutiveMargin_lower (spec := spec) (B₁ := B) (protocolBounds r h) T f

end PermanssonResearch.Composition.EquilibriumTransport
