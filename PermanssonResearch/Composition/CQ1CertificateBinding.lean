import PermanssonResearch.Composition.FinitePropertyBinding

/-! CQ-1 is a separate complete provider obligation. Source admissibility,
the full literal comparison set, property, horizon and exact margin are
retained. Realized-model certification does not assert source factorization
equivalence. -/
namespace PermanssonResearch.Composition
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ReverseSolver
open PermanssonResearch.ReverseSolver.FiniteStrategicRealization
open PermanssonResearch.ConstitutiveQuasi
set_option autoImplicit false
attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov

variable {ns nx na : ℕ}

def CQ1For (s : FiniteProviderSubject ns nx na)
    (K0 K1 : RationalMarkovMatrix (ns * nx)) : Prop :=
  ∃ C : ConstitutiveComparisonSet (realizedModel K0) (spec s.region s.basin),
    C.states = liftSet s.comparison ∧
    FiniteConstitutiveCertificate (realizedModel K0) (spec s.region s.basin)
      (researchActionFamily K0) C (rationalStrategicIntervention K0 K1) s.horizon
      (prefixScore s.propertySet s.horizon) (ENNReal.ofReal (s.eta : ℝ)) (s.kappa : ℝ) ∧
    constitutiveMargin (realizedModel K0) (spec s.region s.basin) (researchActionFamily K0)
      ((prefixScore s.propertySet s.horizon).toRegimeProperty s.horizon) C
      (rationalStrategicIntervention K0 K1) = s.kappa

def CQ1ReceiptValid (p : FiniteProviderPayload ns nx na) : Prop :=
  checkCQ1 p.receipt.K0 p.receipt.K1 p.subject.region p.subject.basin
    p.subject.comparison p.subject.propertySet p.subject.horizon p.subject.eta
    p.subject.kappa p.subject.firstStart p.subject.secondStart = true

def CQ1Guarantee (p : FiniteProviderPayload ns nx na) : Prop :=
  originalAdmissible p.subject ∧
  checkCQ1 (inducedMatrix p.subject.base) (inducedMatrix p.subject.treated)
    p.subject.region p.subject.basin p.subject.comparison p.subject.propertySet
    p.subject.horizon p.subject.eta p.subject.kappa
    p.subject.firstStart p.subject.secondStart = true ∧
  CQ1For p.subject (inducedMatrix p.subject.base) (inducedMatrix p.subject.treated)

theorem checked_cq1_binding (p : FiniteProviderPayload ns nx na)
    (hb : MatricesBound p) (ha : originalAdmissible p.subject)
    (hc : CQ1ReceiptValid p) : CQ1Guarantee p := by
  unfold CQ1ReceiptValid at hc
  rw [hb.1, hb.2.1] at hc
  exact ⟨ha,hc,checked_finite_constitutive_certificate _ _ _ _ _ _ _ _ _ _ _ hc⟩

end PermanssonResearch.Composition
