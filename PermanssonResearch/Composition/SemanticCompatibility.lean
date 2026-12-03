import PermanssonResearch.Composition.CapabilityContract

/-! Typed semantic subjects and explicit entailments. Digests do not
establish equality or supply a mathematical transport theorem. -/
namespace PermanssonResearch.Composition
set_option autoImplicit false
universe u

structure Judgement (S : Type u) where
  subject : S
  property : S → Prop

def Judgement.Holds {S : Type u} (j : Judgement S) : Prop :=
  j.property j.subject

structure ExactLink {S : Type u} (a b : Judgement S) : Prop where
  sameSubject : a.subject = b.subject
  entails : ∀ s, a.property s → b.property s

structure SemanticTransport {S : Type u} (a b : Judgement S) : Prop where
  implication : a.Holds → b.Holds

theorem exactLink_sound {S : Type u} {a b : Judgement S}
    (h : ExactLink a b) (ha : a.Holds) : b.Holds := by
  change b.property b.subject
  rw [← h.sameSubject]
  exact h.entails a.subject ha

theorem exactLink_transport {S : Type u} {a b : Judgement S}
    (h : ExactLink a b) : SemanticTransport a b :=
  ⟨exactLink_sound h⟩

theorem identity_transport {S : Type u} (a : Judgement S) :
    SemanticTransport a a := ⟨fun h => h⟩

theorem transport_trans {S : Type u} {a b c : Judgement S}
    (hab : SemanticTransport a b) (hbc : SemanticTransport b c) :
    SemanticTransport a c :=
  ⟨fun h => hbc.implication (hab.implication h)⟩

end PermanssonResearch.Composition
