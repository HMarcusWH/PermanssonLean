import PermanssonResearch.MultiAgent.EndogenousClock

/-! Exact strictness boundary for finite endogenous clocks.
The permitted key is the existing anchorUpdateKey, including the anchor's
own phase and action, but excluding the other action and realized world.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace PermanssonResearch.MultiAgent.EndogenousClock

open PermanssonLean
open PrivateClock (drop phase dropInput rows)
set_option autoImplicit false

variable {S0 S1 S2 X A1 A2 T : Type*}
variable [MeasurableSpace S0] [MeasurableSpace S1] [MeasurableSpace S2]
variable [MeasurableSpace X] [MeasurableSpace A1] [MeasurableSpace A2] [MeasurableSpace T]
variable [Fintype S0] [Fintype S1] [Fintype S2] [Fintype X] [Fintype A1] [Fintype A2] [Fintype T]
variable [MeasurableSingletonClass S0] [MeasurableSingletonClass S1]
variable [MeasurableSingletonClass S2] [MeasurableSingletonClass X]
variable [MeasurableSingletonClass A1] [MeasurableSingletonClass A2] [MeasurableSingletonClass T]

/-- Sufficient factorization through the exact allowed update key. In finite
spaces the factor function is measurable; no treated input is added to it. -/
theorem clock_autonomy_of_key_factor
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (f : (S0 × (S2 × T)) × A2 → T)
    (hnext : ∀ i, next i = f (anchorUpdateKey i))
    (ha : ∀ t, IsStrictlyNonReactive (a t)) :
    IsStrictlyNonReactive (anchor a next) := by
  classical
  let p : T → Kernel (S0 × S2) A2 := fun t => Classical.choose (ha t).action_factors
  let u : T → Kernel ((S0 × S2) × A2) S2 := fun t => Classical.choose (ha t).update_factors
  have hp t : (a t).action = (p t).comap anchorKey measurable_anchorKey :=
    Classical.choose_spec (ha t).action_factors
  have hu t : (a t).update = (u t).comap anchorUpdateKey measurable_anchorUpdateKey :=
    Classical.choose_spec (ha t).update_factors
  refine ⟨⟨rows (fun k : S0 × (S2 × T) => p k.2.2 (k.1,k.2.1)),?_⟩,
    ⟨rows (fun k : (S0 × (S2 × T)) × A2 =>
      (u k.1.2.2 ((k.1.1,k.1.2.1),k.2)).prod (Measure.dirac (f k))),?_⟩⟩
  · apply Kernel.ext
    intro y
    change (a (phase y)).action (drop y) = p (phase y) (anchorKey (drop y))
    rw [hp,Kernel.comap_apply]
  · apply Kernel.ext
    intro i
    change ((a (phase i.1.1)).update (dropInput i)).prod (Measure.dirac (next i)) =
      (u (phase i.1.1) (anchorUpdateKey (dropInput i))).prod
        (Measure.dirac (f (anchorUpdateKey i)))
    rw [hu,Kernel.comap_apply,hnext]

/-- Two inputs with equal permitted key and different next clocks refute
strict nonreactivity of the actual lifted private update. The clock-coordinate
event has probabilities one and zero. -/
theorem not_strict_of_same_key_clock_ne
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (i j : ClockInput S0 S1 S2 X A1 A2 T)
    (hk : anchorUpdateKey i = anchorUpdateKey j) (hn : next i ≠ next j) :
    ¬ IsStrictlyNonReactive (anchor a next) := by
  classical
  intro hs
  have he := hs.update_eq hk
  have h := congrArg (fun μ : Measure (S2 × T) => μ (Set.univ ×ˢ {next i})) he
  rw [update_clock_mass, update_clock_mass] at h
  simp [hn] at h

end PermanssonResearch.MultiAgent.EndogenousClock
