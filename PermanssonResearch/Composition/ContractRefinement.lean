import PermanssonResearch.Composition.CapabilityContract

/-! A refinement must establish the old premises and prove the requested
new conclusion from the old guarantee. -/
namespace PermanssonResearch.Composition
set_option autoImplicit false
universe u v w z

def refineContract {S : Type u} {I : Type v} {O : Type w} {R : Type z}
    (c : CapabilityContract S I O R) (A : S → I → Prop)
    (G : S → I → O → Prop)
    (ha : ∀ s i, A s i → c.premise s i)
    (hg : ∀ s i o, A s i → c.guarantee s i o → G s i o) :
    CapabilityContract S I O R where
  premise := A
  guarantee := G
  accepts := c.accepts
  sound := fun s i o r hp hr =>
    hg s i o hp (checkedGuarantee c s i o r (ha s i hp) hr)

theorem refinement_sound {S : Type u} {I : Type v} {O : Type w} {R : Type z}
    (c : CapabilityContract S I O R) (A : S → I → Prop)
    (G : S → I → O → Prop)
    (ha : ∀ s i, A s i → c.premise s i)
    (hg : ∀ s i o, A s i → c.guarantee s i o → G s i o)
    (s : S) (i : I) (o : O) (r : R) (hp : A s i) (hr : c.accepts s i o r) :
    (refineContract c A G ha hg).guarantee s i o :=
  checkedGuarantee (refineContract c A G ha hg) s i o r hp hr

end PermanssonResearch.Composition
