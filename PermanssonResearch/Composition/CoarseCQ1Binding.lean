import PermanssonResearch.Composition.QuotientPropertyTransport

/-! R4b: explicitly supplied, separately admissible coarse typed sources.
No alpha/P/U factorization is inferred from lumpability or margin equality.
Certificates below concern the canonical realized induced-law models, not
coarse primitive intertwining, exact GR/PR, or empirical identification. -/
namespace PermanssonResearch.Composition

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt
open PermanssonResearch.ReverseSolver
open PermanssonResearch.ReverseSolver.FiniteStrategicRealization
open PermanssonResearch.ConstitutiveQuasi
set_option autoImplicit false
attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov

variable {ns nx na ms mx n m : ℕ}

structure CoarseCQ1Inputs (ms mx na : ℕ) where
  base : FiniteWorldInput ms mx na
  treated : FiniteWorldInput ms mx na
  approxBase : FiniteWorldInput ms mx na
  approxTreated : FiniteWorldInput ms mx na
  firstStart : Fin (ms * mx)
  secondStart : Fin (ms * mx)

/-- The label comes from the fine subject. Both coarse pairs must independently
satisfy its held-fixed obligations. The coarse approximate pair additionally
shares the original coarse feasibility and world kernel. -/
def CoarseSourceAdmissible (p : FiniteProviderPayload ns nx na)
    (w : CoarseCQ1Inputs ms mx na) : Prop :=
  sourcePairAdmissible p.subject.target w.base w.treated ∧
  HeldFixed w.base w.approxBase ∧ HeldFixed w.base w.approxTreated ∧
  sourcePairAdmissible p.subject.target w.approxBase w.approxTreated

def CoarseSourceMatrixChecks (d : ExactQuotientData ns nx ms mx)
    (w : CoarseCQ1Inputs ms mx na) : Prop :=
  checkMatrixBinding w.base d.K0 = true ∧ checkMatrixBinding w.treated d.K1 = true ∧
  checkMatrixBinding w.approxBase d.A0 = true ∧ checkMatrixBinding w.approxTreated d.A1 = true

instance (d : ExactQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na) :
    Decidable (CoarseSourceMatrixChecks d w) := by
  unfold CoarseSourceMatrixChecks
  infer_instance

def CoarseSourceBound (d : ExactQuotientData ns nx ms mx)
    (w : CoarseCQ1Inputs ms mx na) : Prop :=
  d.K0 = inducedMatrix w.base ∧ d.K1 = inducedMatrix w.treated ∧
  d.A0 = inducedMatrix w.approxBase ∧ d.A1 = inducedMatrix w.approxTreated

theorem checked_coarse_source_matrices (d : ExactQuotientData ns nx ms mx)
    (w : CoarseCQ1Inputs ms mx na) (h : CoarseSourceMatrixChecks d w) :
    CoarseSourceBound d w :=
  ⟨checkMatrixBinding_sound _ _ h.1, checkMatrixBinding_sound _ _ h.2.1,
    checkMatrixBinding_sound _ _ h.2.2.1, checkMatrixBinding_sound _ _ h.2.2.2⟩

def inheritedApproxEta (p : FiniteProviderPayload ns nx na) : ℚ :=
  min 1 (p.subject.eta + env p.receipt.delta0 p.subject.horizon)

def CoarseCQ1Checks (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na) : Prop :=
  CoarseSourceMatrixChecks d w ∧
  checkCQ1 d.K0 d.K1 d.region d.basin d.comparison d.propertySet
    p.subject.horizon p.subject.eta d.originalMargin w.firstStart w.secondStart = true ∧
  checkCQ1 d.A0 d.A1 d.region d.basin d.comparison d.propertySet
    p.subject.horizon (inheritedApproxEta p) d.approximateMargin w.firstStart w.secondStart = true ∧
  checkCQ1 p.receipt.A0 p.receipt.A1 p.subject.region p.subject.basin p.subject.comparison
    p.subject.propertySet p.subject.horizon (inheritedApproxEta p) d.approximateMargin
    p.subject.firstStart p.subject.secondStart = true

instance (p : FiniteProviderPayload ns nx na) (d : ExactQuotientData ns nx ms mx)
    (w : CoarseCQ1Inputs ms mx na) : Decidable (CoarseCQ1Checks p d w) := by
  unfold CoarseCQ1Checks
  infer_instance

def checkCoarseCQ1 (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na) : Bool :=
  decide (CoarseCQ1Checks p d w)

theorem checkCoarseCQ1_sound (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na)
    (h : checkCoarseCQ1 p d w = true) : CoarseCQ1Checks p d w := by
  unfold checkCoarseCQ1 at h
  exact of_decide_eq_true h

/-- An actual finite CQ-1 certificate and its exact original constitutive
margin on the declared realized model, not just a numerical minimum. -/
def RealizedPairCQ1 (K J : RationalMarkovMatrix n)
    (R B C Q : Finset (Fin n)) (L : ℕ) (η κ : ℚ) : Prop :=
  ∃ D : ConstitutiveComparisonSet (realizedModel K) (spec R B),
    D.states = liftSet C ∧
    FiniteConstitutiveCertificate (realizedModel K) (spec R B)
      (researchActionFamily K) D (rationalStrategicIntervention K J) L
      (prefixScore Q L) (ENNReal.ofReal (η : ℝ)) (κ : ℝ) ∧
    constitutiveMargin (realizedModel K) (spec R B) (researchActionFamily K)
      ((prefixScore Q L).toRegimeProperty L) D (rationalStrategicIntervention K J) = κ

theorem checked_realized_pair_cq1 (K J : RationalMarkovMatrix n)
    (R B C Q : Finset (Fin n)) (L : ℕ) (η κ : ℚ) (y z : Fin n)
    (h : checkCQ1 K J R B C Q L η κ y z = true) :
    RealizedPairCQ1 K J R B C Q L η κ :=
  checked_finite_constitutive_certificate K J R B C Q L η κ y z h

/-- Actual fine/coarse margins are equal on their respective certified
comparison sets. The common rational minimum is part of each certificate. -/
def RealizedPairCorrespondence
    (K J : RationalMarkovMatrix n) (A T : RationalMarkovMatrix m)
    (R B C Q : Finset (Fin n)) (Rc Bc Cc Qc : Finset (Fin m))
    (L : ℕ) (η κ : ℚ) : Prop :=
  ∃ D : ConstitutiveComparisonSet (realizedModel K) (spec R B),
    ∃ E : ConstitutiveComparisonSet (realizedModel A) (spec Rc Bc),
      D.states = liftSet C ∧ E.states = liftSet Cc ∧
      FiniteConstitutiveCertificate (realizedModel K) (spec R B)
        (researchActionFamily K) D (rationalStrategicIntervention K J) L
        (prefixScore Q L) (ENNReal.ofReal (η : ℝ)) (κ : ℝ) ∧
      FiniteConstitutiveCertificate (realizedModel A) (spec Rc Bc)
        (researchActionFamily A) E (rationalStrategicIntervention A T) L
        (prefixScore Qc L) (ENNReal.ofReal (η : ℝ)) (κ : ℝ) ∧
      constitutiveMargin (realizedModel K) (spec R B) (researchActionFamily K)
        ((prefixScore Q L).toRegimeProperty L) D (rationalStrategicIntervention K J) =
      constitutiveMargin (realizedModel A) (spec Rc Bc) (researchActionFamily A)
        ((prefixScore Qc L).toRegimeProperty L) E (rationalStrategicIntervention A T)

theorem realized_pair_margin_correspondence
    (K J : RationalMarkovMatrix n) (A T : RationalMarkovMatrix m)
    (R B C Q : Finset (Fin n)) (Rc Bc Cc Qc : Finset (Fin m))
    (L : ℕ) (η κ : ℚ)
    (hf : RealizedPairCQ1 K J R B C Q L η κ)
    (hc : RealizedPairCQ1 A T Rc Bc Cc Qc L η κ) :
    RealizedPairCorrespondence K J A T R B C Q Rc Bc Cc Qc L η κ := by
  obtain ⟨D, hD, hDF, hDm⟩ := hf
  obtain ⟨E, hE, hEF, hEm⟩ := hc
  exact ⟨D,E,hD,hE,hDF,hEF,hDm.trans hEm.symm⟩

structure CoarseCQ1Guarantee (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na) : Prop where
  sourceAdmissible : CoarseSourceAdmissible p w
  sourceBound : CoarseSourceBound d w
  geometry : QuotientGeometryChecks p d
  fineOriginal : RealizedPairCQ1 (inducedMatrix p.subject.base) (inducedMatrix p.subject.treated)
    p.subject.region p.subject.basin p.subject.comparison p.subject.propertySet
    p.subject.horizon p.subject.eta d.originalMargin
  coarseOriginal : RealizedPairCQ1 (inducedMatrix w.base) (inducedMatrix w.treated)
    d.region d.basin d.comparison d.propertySet p.subject.horizon p.subject.eta d.originalMargin
  fineApproximate : RealizedPairCQ1 (inducedMatrix p.subject.approxBase) (inducedMatrix p.subject.approxTreated)
    p.subject.region p.subject.basin p.subject.comparison p.subject.propertySet
    p.subject.horizon (inheritedApproxEta p) d.approximateMargin
  coarseApproximate : RealizedPairCQ1 (inducedMatrix w.approxBase) (inducedMatrix w.approxTreated)
    d.region d.basin d.comparison d.propertySet p.subject.horizon (inheritedApproxEta p) d.approximateMargin
  originalMarginBound : d.originalMargin = p.subject.kappa
  retainedLowerBound : p.subject.kappa - env p.receipt.delta0 p.subject.horizon -
    env p.receipt.deltaJ p.subject.horizon ≤ d.approximateMargin

theorem checked_coarse_cq1_guarantee (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na)
    (hb : MatricesBound p) (hOriginal : CQ1ReceiptValid p)
    (hq : QuotientGuarantee p d) (ha : CoarseSourceAdmissible p w)
    (h : checkCoarseCQ1 p d w = true) : CoarseCQ1Guarantee p d w := by
  obtain ⟨hm,hc0,hcA,hfA⟩ := checkCoarseCQ1_sound p d w h
  have hw := checked_coarse_source_matrices d w hm
  unfold CQ1ReceiptValid at hOriginal
  rw [hb.1, hb.2.1, ← hq.originalMarginBound] at hOriginal
  rw [hb.2.2.1, hb.2.2.2] at hfA
  rw [hw.1, hw.2.1] at hc0
  rw [hw.2.2.1, hw.2.2.2] at hcA
  exact ⟨ha,hw,hq.geometry,
    checked_realized_pair_cq1 _ _ _ _ _ _ _ _ _ _ _ hOriginal,
    checked_realized_pair_cq1 _ _ _ _ _ _ _ _ _ _ _ hc0,
    checked_realized_pair_cq1 _ _ _ _ _ _ _ _ _ _ _ hfA,
    checked_realized_pair_cq1 _ _ _ _ _ _ _ _ _ _ _ hcA,
    hq.originalMarginBound,hq.retainedLowerBound⟩

theorem coarse_original_correspondence (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na)
    (h : CoarseCQ1Guarantee p d w) :
    RealizedPairCorrespondence
      (inducedMatrix p.subject.base) (inducedMatrix p.subject.treated)
      (inducedMatrix w.base) (inducedMatrix w.treated)
      p.subject.region p.subject.basin p.subject.comparison p.subject.propertySet
      d.region d.basin d.comparison d.propertySet p.subject.horizon p.subject.eta d.originalMargin :=
  realized_pair_margin_correspondence _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.fineOriginal h.coarseOriginal

theorem coarse_approximate_correspondence (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) (w : CoarseCQ1Inputs ms mx na)
    (h : CoarseCQ1Guarantee p d w) :
    RealizedPairCorrespondence
      (inducedMatrix p.subject.approxBase) (inducedMatrix p.subject.approxTreated)
      (inducedMatrix w.approxBase) (inducedMatrix w.approxTreated)
      p.subject.region p.subject.basin p.subject.comparison p.subject.propertySet
      d.region d.basin d.comparison d.propertySet p.subject.horizon (inheritedApproxEta p) d.approximateMargin :=
  realized_pair_margin_correspondence _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.fineApproximate h.coarseApproximate

theorem coarse_cq1_after_pipeline (p : FiniteProviderPayload ns nx na)
    (t : PrefixBudgetTables (ns * nx)) (d : ExactQuotientData ns nx ms mx)
    (w : CoarseCQ1Inputs ms mx na)
    (he : ∀ i, providerExternal p i) (hr : ∀ i, providerReceiptValid p i)
    (hc : checkPropertyTables p t = true) (hq : checkExactQuotient p d = true)
    (ha : CoarseSourceAdmissible p w) (h : checkCoarseCQ1 p d w = true) :
    ComposedR4Guarantee p t d ∧ CoarseCQ1Guarantee p d w := by
  have up := quotient_after_pipeline p t d he hr hc hq
  have hb : MatricesBound p := finite_provider_pipeline_sound p he hr 0
  exact ⟨up,checked_coarse_cq1_guarantee p d w hb (hr 2) up.2 ha h⟩

end PermanssonResearch.Composition
