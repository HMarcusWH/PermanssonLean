/-! A-01a typed assume-guarantee contracts. A receipt is not a proof of
an unestablished external premise. -/
namespace PermanssonResearch.Composition
set_option autoImplicit false
universe u v w z

structure CapabilityContract (S : Type u) (I : Type v) (O : Type w) (R : Type z) where
  premise : S → I → Prop
  guarantee : S → I → O → Prop
  accepts : S → I → O → R → Prop
  sound : ∀ s i o r, premise s i → accepts s i o r → guarantee s i o

theorem checkedGuarantee {S : Type u} {I : Type v} {O : Type w} {R : Type z}
    (c : CapabilityContract S I O R) (s : S) (i : I) (o : O) (r : R)
    (ha : c.premise s i) (hr : c.accepts s i o r) :
    c.guarantee s i o :=
  c.sound s i o r ha hr

end PermanssonResearch.Composition
