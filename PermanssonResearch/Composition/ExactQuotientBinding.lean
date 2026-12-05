import PermanssonResearch.Composition.PrefixPropertyBudget
import PermanssonResearch.ApplicationBridge.QuotientReceipt

/-! R4a: literal typed state projection and all four induced-matrix roles.
No coarse strategic factorization, exact regime, or coarse CQ-1 is inferred. -/
namespace PermanssonResearch.Composition

open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt
open PermanssonResearch.ApplicationBridge.QuotientReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false

variable {ns nx na ms mx n : ℕ}

structure ExactQuotientData (ns nx ms mx : ℕ) where
  strategicMap : Fin ns → Fin ms
  worldMap : Fin nx → Fin mx
  K0 : RationalMarkovMatrix (ms * mx)
  K1 : RationalMarkovMatrix (ms * mx)
  A0 : RationalMarkovMatrix (ms * mx)
  A1 : RationalMarkovMatrix (ms * mx)
  region : Finset (Fin (ms * mx))
  basin : Finset (Fin (ms * mx))
  comparison : Finset (Fin (ms * mx))
  propertySet : Finset (Fin (ms * mx))
  regionTables : PrefixBudgetTables (ms * mx)
  propertyTables : PrefixBudgetTables (ms * mx)
  originalMargin : ℚ
  approximateMargin : ℚ

def ExactQuotientData.projection (d : ExactQuotientData ns nx ms mx)
    (y : Fin (ns * nx)) : Fin (ms * mx) :=
  let z := (jointIndex (ns := ns) (nx := nx)).symm y
  jointIndex (d.strategicMap z.1, d.worldMap z.2)

def QuotientGeometryChecks (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) : Prop :=
  (Finset.univ : Finset (Fin ns)).image d.strategicMap = Finset.univ ∧
  (Finset.univ : Finset (Fin nx)).image d.worldMap = Finset.univ ∧
  ms * mx < ns * nx ∧
  p.subject.region = liftRegion d.projection d.region ∧
  p.subject.propertySet = liftRegion d.projection d.propertySet ∧
  d.basin = p.subject.basin.image d.projection ∧
  d.comparison = p.subject.comparison.image d.projection

instance (p : FiniteProviderPayload ns nx na) (d : ExactQuotientData ns nx ms mx) :
    Decidable (QuotientGeometryChecks p d) := by
  unfold QuotientGeometryChecks
  infer_instance

def FourLumpable (p : FiniteProviderPayload ns nx na) (d : ExactQuotientData ns nx ms mx) : Prop :=
  Lumpable p.receipt.K0 d.K0 d.projection ∧
  Lumpable p.receipt.K1 d.K1 d.projection ∧
  Lumpable p.receipt.A0 d.A0 d.projection ∧
  Lumpable p.receipt.A1 d.A1 d.projection

instance (p : FiniteProviderPayload ns nx na) (d : ExactQuotientData ns nx ms mx) :
    Decidable (FourLumpable p d) := by
  unfold FourLumpable
  infer_instance

def ActualLumpability (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) : Prop :=
  Lumpable (inducedMatrix p.subject.base) d.K0 d.projection ∧
  Lumpable (inducedMatrix p.subject.treated) d.K1 d.projection ∧
  Lumpable (inducedMatrix p.subject.approxBase) d.A0 d.projection ∧
  Lumpable (inducedMatrix p.subject.approxTreated) d.A1 d.projection

def CoarseTableChecks (d : ExactQuotientData ns nx ms mx)
    (Q : Finset (Fin (ms * mx))) (L : ℕ) (t : PrefixBudgetTables (ms * mx)) : Prop :=
  checkSurvivalTable d.K0 Q L t.originalBase = true ∧
  checkSurvivalTable d.K1 Q L t.originalTreated = true ∧
  checkSurvivalTable d.A0 Q L t.approximateBase = true ∧
  checkSurvivalTable d.A1 Q L t.approximateTreated = true

instance (d : ExactQuotientData ns nx ms mx)
    (Q : Finset (Fin (ms * mx))) (L : ℕ) (t : PrefixBudgetTables (ms * mx)) :
    Decidable (CoarseTableChecks d Q L t) := by
  unfold CoarseTableChecks
  infer_instance

/-- An attained minimum of a finite, nonempty effect image. This is not
a ConstitutiveComparisonSet, which has an additional nontriviality premise. -/
def FiniteMarginWitness (B : Finset (Fin n)) (f : Fin n → ℚ) (k : ℚ) : Prop :=
  (∀ y ∈ B, k ≤ f y) ∧ ∃ y ∈ B, f y = k

instance (B : Finset (Fin n)) (f : Fin n → ℚ) (k : ℚ) :
    Decidable (FiniteMarginWitness B f k) := by
  unfold FiniteMarginWitness
  infer_instance

def finiteEffect (K J : RationalMarkovMatrix n) (Q : Finset (Fin n)) (L : ℕ)
    (y : Fin n) : ℚ :=
  |FiniteScoreReceipt.survival K Q L y - FiniteScoreReceipt.survival J Q L y|

def FineMarginChecks (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) : Prop :=
  FiniteMarginWitness p.subject.comparison
    (finiteEffect p.receipt.K0 p.receipt.K1 p.subject.propertySet p.subject.horizon) d.originalMargin ∧
  FiniteMarginWitness p.subject.comparison
    (finiteEffect p.receipt.A0 p.receipt.A1 p.subject.propertySet p.subject.horizon) d.approximateMargin ∧
  d.originalMargin = p.subject.kappa ∧
  p.subject.kappa - env p.receipt.delta0 p.subject.horizon -
    env p.receipt.deltaJ p.subject.horizon ≤ d.approximateMargin

instance (p : FiniteProviderPayload ns nx na) (d : ExactQuotientData ns nx ms mx) :
    Decidable (FineMarginChecks p d) := by
  unfold FineMarginChecks
  infer_instance

def ExactQuotientChecks (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) : Prop :=
  QuotientGeometryChecks p d ∧ FourLumpable p d ∧
  CoarseTableChecks d d.region p.subject.horizon d.regionTables ∧
  CoarseTableChecks d d.propertySet p.subject.horizon d.propertyTables ∧
  FineMarginChecks p d

instance (p : FiniteProviderPayload ns nx na) (d : ExactQuotientData ns nx ms mx) :
    Decidable (ExactQuotientChecks p d) := by
  unfold ExactQuotientChecks
  infer_instance

def checkExactQuotient (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) : Bool :=
  decide (ExactQuotientChecks p d)

theorem checkExactQuotient_sound (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) (h : checkExactQuotient p d = true) :
    ExactQuotientChecks p d := by
  unfold checkExactQuotient at h
  exact of_decide_eq_true h

/-- Bind lumpability of the supplied matrices to their actual R1 sources. -/
theorem checked_actual_lumpability (p : FiniteProviderPayload ns nx na)
    (d : ExactQuotientData ns nx ms mx) (hb : MatricesBound p) (h : FourLumpable p d) :
    ActualLumpability p d := by
  unfold FourLumpable at h
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at h
  exact h

end PermanssonResearch.Composition
