import PermanssonResearch.Composition.CQ1CertificateBinding

/-! R2 uses the preceding checked CQ-1 premise, not merely a retention
receipt or a receipt hash. Both approximate matrices and held-fixed source
primitives remain explicit. -/
namespace PermanssonResearch.Composition
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt
open PermanssonResearch.ReverseSolver
open PermanssonResearch.ReverseSolver.FiniteStrategicRealization
open PermanssonResearch.ConstitutiveQuasi
set_option autoImplicit false
attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov

variable {ns nx na : ℕ}

def TransportFor (s : FiniteProviderSubject ns nx na)
    (K0 K1 A0 A1 : RationalMarkovMatrix (ns * nx)) (d0 dJ : ℚ) : Prop :=
  ∃ C : ConstitutiveComparisonSet (realizedModel K0) (spec s.region s.basin),
    C.states = liftSet s.comparison ∧
    (transportComparisonSet (realizedModel K0) (realizedModel A0) (spec s.region s.basin) C).states =
      liftSet s.comparison ∧
    FiniteConstitutiveCertificate (realizedModel A0) (spec s.region s.basin)
      (researchActionFamily A0)
      (transportComparisonSet (realizedModel K0) (realizedModel A0) (spec s.region s.basin) C)
      (rationalStrategicIntervention A0 A1) s.horizon (prefixScore s.propertySet s.horizon)
      (clampedPersistenceError (ENNReal.ofReal (s.eta : ℝ))
        ((env d0 s.horizon : ℚ) : ℝ))
      (((s.kappa - env d0 s.horizon - env dJ s.horizon : ℚ) : ℝ))

def TransportReceiptValid (p : FiniteProviderPayload ns nx na) : Prop :=
  checkTransport p.receipt.K0 p.receipt.K1 p.receipt.A0 p.receipt.A1
    p.subject.horizon p.subject.kappa p.receipt.delta0 p.receipt.deltaJ = true

def TransportGuarantee (p : FiniteProviderPayload ns nx na) : Prop :=
  approximateAdmissible p.subject ∧
  TransportFor p.subject (inducedMatrix p.subject.base) (inducedMatrix p.subject.treated)
    (inducedMatrix p.subject.approxBase) (inducedMatrix p.subject.approxTreated)
    p.receipt.delta0 p.receipt.deltaJ

theorem checked_transport_binding (p : FiniteProviderPayload ns nx na)
    (hb : MatricesBound p) (hc : CQ1Guarantee p)
    (ha : approximateAdmissible p.subject) (ht : TransportReceiptValid p) :
    TransportGuarantee p := by
  unfold TransportReceiptValid at ht
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at ht
  exact ⟨ha, checked_transported_certificate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc.2.1 ht⟩

end PermanssonResearch.Composition
