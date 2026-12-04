import PermanssonResearch.Composition.PipelineSoundness
import PermanssonResearch.ApplicationBridge.CQ1TransportReceipt

/-! A-01b: literal finite source subjects. The reflected source primitives and
the canonical realized matrix model are distinguished. The latter does not
identify an external factorization or authorize any intervention. -/
namespace PermanssonResearch.Composition
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false

inductive PrimitiveTarget where
  | alpha
  | update
  | both
  deriving DecidableEq

def sourcePairAdmissible {ns nx na : ℕ} (target : PrimitiveTarget)
    (base treated : FiniteWorldInput ns nx na) : Prop :=
  HeldFixed base treated ∧
  match target with
  | .alpha => ∀ s x a xp sp, treated.update s x a xp sp = base.update s x a xp sp
  | .update => ∀ s x a, treated.alpha s x a = base.alpha s x a
  | .both => True

structure FiniteProviderSubject (ns nx na : ℕ) where
  base : FiniteWorldInput ns nx na
  treated : FiniteWorldInput ns nx na
  approxBase : FiniteWorldInput ns nx na
  approxTreated : FiniteWorldInput ns nx na
  target : PrimitiveTarget
  region : Finset (Fin (ns * nx))
  basin : Finset (Fin (ns * nx))
  comparison : Finset (Fin (ns * nx))
  propertySet : Finset (Fin (ns * nx))
  horizon : ℕ
  eta : ℚ
  kappa : ℚ
  firstStart : Fin (ns * nx)
  secondStart : Fin (ns * nx)

variable {ns nx na : ℕ}

def originalAdmissible (s : FiniteProviderSubject ns nx na) : Prop :=
  sourcePairAdmissible s.target s.base s.treated

def approximateAdmissible (s : FiniteProviderSubject ns nx na) : Prop :=
  HeldFixed s.base s.approxBase ∧ HeldFixed s.base s.approxTreated ∧
    sourcePairAdmissible s.target s.approxBase s.approxTreated

theorem original_held_fixed {s : FiniteProviderSubject ns nx na}
    (h : originalAdmissible s) : HeldFixed s.base s.treated := h.1

theorem approximate_held_fixed {s : FiniteProviderSubject ns nx na}
    (h : approximateAdmissible s) :
    HeldFixed s.base s.approxBase ∧ HeldFixed s.base s.approxTreated :=
  ⟨h.1,h.2.1⟩

structure FiniteProviderReceipts (n : ℕ) where
  K0 : RationalMarkovMatrix n
  K1 : RationalMarkovMatrix n
  A0 : RationalMarkovMatrix n
  A1 : RationalMarkovMatrix n
  baseTable : ℕ → Fin n → ℚ
  treatedTable : ℕ → Fin n → ℚ
  delta0 : ℚ
  deltaJ : ℚ

structure FiniteProviderPayload (ns nx na : ℕ) where
  subject : FiniteProviderSubject ns nx na
  receipt : FiniteProviderReceipts (ns * nx)

end PermanssonResearch.Composition
