import PermanssonResearch.Composition.FiniteProviderSubject

/-! R1: every supplied rational matrix is checked against every ordered atom
of its own reflected source. Equality of dimensions is not matrix binding. -/
namespace PermanssonResearch.Composition
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false

variable {ns nx na n : ℕ}

def MatrixBinding (w : FiniteWorldInput ns nx na)
    (K : RationalMarkovMatrix (ns * nx)) : Prop :=
  ∀ i j, K.entry i j = (inducedMatrix w).entry i j

instance (w : FiniteWorldInput ns nx na) (K : RationalMarkovMatrix (ns * nx)) :
    Decidable (MatrixBinding w K) := by
  unfold MatrixBinding
  infer_instance

def checkMatrixBinding (w : FiniteWorldInput ns nx na)
    (K : RationalMarkovMatrix (ns * nx)) : Bool :=
  decide (MatrixBinding w K)

theorem matrix_eq_of_entries {K L : RationalMarkovMatrix n}
    (h : ∀ i j, K.entry i j = L.entry i j) : K = L := by
  cases K with
  | mk ke kn ks =>
    cases L with
    | mk le ln ls =>
      have he : ke = le := funext fun i => funext fun j => h i j
      subst le
      rfl

theorem matrixBinding_eq {w : FiniteWorldInput ns nx na}
    {K : RationalMarkovMatrix (ns * nx)} (h : MatrixBinding w K) :
    K = inducedMatrix w :=
  matrix_eq_of_entries h

theorem checkMatrixBinding_sound (w : FiniteWorldInput ns nx na)
    (K : RationalMarkovMatrix (ns * nx))
    (h : checkMatrixBinding w K = true) : K = inducedMatrix w := by
  unfold checkMatrixBinding at h
  exact matrixBinding_eq (of_decide_eq_true h)

theorem bound_matrix_atom {w : FiniteWorldInput ns nx na}
    {K : RationalMarkovMatrix (ns * nx)} (h : MatrixBinding w K)
    (i j : Fin (ns * nx)) :
    K.entry i j = w.inducedAtom (jointIndex.symm i) (jointIndex.symm j) :=
  h i j

def MatrixChecks (p : FiniteProviderPayload ns nx na) : Prop :=
  checkMatrixBinding p.subject.base p.receipt.K0 = true ∧
  checkMatrixBinding p.subject.treated p.receipt.K1 = true ∧
  checkMatrixBinding p.subject.approxBase p.receipt.A0 = true ∧
  checkMatrixBinding p.subject.approxTreated p.receipt.A1 = true

def MatricesBound (p : FiniteProviderPayload ns nx na) : Prop :=
  p.receipt.K0 = inducedMatrix p.subject.base ∧
  p.receipt.K1 = inducedMatrix p.subject.treated ∧
  p.receipt.A0 = inducedMatrix p.subject.approxBase ∧
  p.receipt.A1 = inducedMatrix p.subject.approxTreated

theorem checked_matrices (p : FiniteProviderPayload ns nx na)
    (h : MatrixChecks p) : MatricesBound p :=
  ⟨checkMatrixBinding_sound _ _ h.1,
   checkMatrixBinding_sound _ _ h.2.1,
   checkMatrixBinding_sound _ _ h.2.2.1,
   checkMatrixBinding_sound _ _ h.2.2.2⟩

end PermanssonResearch.Composition
