import PermanssonResearch.Composition.InducedKernelBinding

/-! The table is prefix survival, including time zero, for the exact bound
matrix. Region retention is not a full certificate of a separate property. -/
namespace PermanssonResearch.Composition
open MeasureTheory ProbabilityTheory
open PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ReverseSolver
open PermanssonResearch.ReverseSolver.FiniteStrategicRealization
open PermanssonResearch.ConstitutiveQuasi
open scoped ENNReal
set_option autoImplicit false
attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov

variable {ns nx na : ℕ}

theorem checked_bound_survival (w : FiniteWorldInput ns nx na)
    (K : RationalMarkovMatrix (ns * nx)) (R : Finset (Fin (ns * nx)))
    (L : ℕ) (table : ℕ → Fin (ns * nx) → ℚ)
    (hb : K = inducedMatrix w) (hc : checkSurvivalTable K R L table = true)
    (t : ℕ) (ht : t ≤ L) (x : Fin (ns * nx)) :
    table t x = survival (inducedMatrix w) R t x := by
  rw [hb] at hc
  unfold checkSurvivalTable at hc
  have he : SurvivalTableChecks (inducedMatrix w) R L table := of_decide_eq_true hc
  exact he ⟨t, Nat.lt_succ_of_le ht⟩ x

theorem checked_bound_prefix (w : FiniteWorldInput ns nx na)
    (K : RationalMarkovMatrix (ns * nx)) (R : Finset (Fin (ns * nx)))
    (L : ℕ) (table : ℕ → Fin (ns * nx) → ℚ)
    (hb : K = inducedMatrix w) (hc : checkSurvivalTable K R L table = true)
    (t : ℕ) (ht : t ≤ L) (x : Fin (ns * nx)) :
    baselinePropertyValue ((prefixScore R t).toRegimeProperty t)
      (realizedModel (inducedMatrix w)) (decode x) = (table t x : ℝ) := by
  rw [baseline_value, checked_bound_survival w K R L table hb hc t ht x]

def SurvivalChecks (p : FiniteProviderPayload ns nx na) : Prop :=
  checkSurvivalTable p.receipt.K0 p.subject.region p.subject.horizon p.receipt.baseTable = true ∧
  checkSurvivalTable p.receipt.K1 p.subject.region p.subject.horizon p.receipt.treatedTable = true

def SurvivalGuarantee (p : FiniteProviderPayload ns nx na) : Prop :=
  ∀ t, t ≤ p.subject.horizon → ∀ x,
    p.receipt.baseTable t x = survival (inducedMatrix p.subject.base) p.subject.region t x ∧
    p.receipt.treatedTable t x = survival (inducedMatrix p.subject.treated) p.subject.region t x

theorem checked_survival_pair (p : FiniteProviderPayload ns nx na)
    (hb : MatricesBound p) (h : SurvivalChecks p) : SurvivalGuarantee p := by
  intro t ht x
  exact ⟨checked_bound_survival _ _ _ _ _ hb.1 h.1 t ht x,
    checked_bound_survival _ _ _ _ _ hb.2.1 h.2 t ht x⟩

end PermanssonResearch.Composition
