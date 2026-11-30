import PermanssonResearch.MultiAgent.EndogenousClock
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Independent chronology with the clock attached to the sampled history.
The reference history is the original unaugmented model's actual action,
world and update draw at the old phase. It is not defined via the lifted
model. Equality is checked as whole measures, not just expected values.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace PermanssonResearch.MultiAgent.EndogenousClock

open PermanssonLean
open PrivateClock (OldState NewState lift drop phase dropInput rows)
set_option autoImplicit false

variable {S0 S1 S2 X A1 A2 T : Type*}
variable [MeasurableSpace S0] [MeasurableSpace S1] [MeasurableSpace S2]
variable [MeasurableSpace X] [MeasurableSpace A1] [MeasurableSpace A2] [MeasurableSpace T]
variable [Fintype S0] [Fintype S1] [Fintype S2] [Fintype X] [Fintype A1] [Fintype A2] [Fintype T]
variable [MeasurableSingletonClass S0] [MeasurableSingletonClass S1]
variable [MeasurableSingletonClass S2] [MeasurableSingletonClass X]
variable [MeasurableSingletonClass A1] [MeasurableSingletonClass A2] [MeasurableSingletonClass T]

attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov
  StrategicWorldModel.oneStepHistoryKernel_isMarkov
  StrategicWorldModel.actionWorldKernel_isMarkov
  StrategicWorldModel.reassociatedUpdate_isMarkov
  StrategicWorldModel.world_isMarkov
  StrategicGenerator.action_isMarkov StrategicGenerator.update_isMarkov

abbrev History (S0 S1 S2 X A1 A2 : Type*) := ((A1 × A2) × X) × GameState S0 S1 S2

private theorem compProd_atom {Y Z W : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W]
    [MeasurableSingletonClass Z] [MeasurableSingletonClass W]
    (κ : Kernel Y Z) (η : Kernel (Y × Z) W)
    [IsMarkovKernel κ] [IsMarkovKernel η] (y : Y) (z : Z) (w : W) :
    (κ ⊗ₖ η) y {(z,w)} = κ y {z} * η (y,z) {w} := by
  rw [Kernel.compProd_apply_eq_compProd_sectR, ← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton z) (measurableSet_singleton w)]
  rw [lintegral_singleton' (Kernel.measurable_coe (Kernel.sectR η y)
    (measurableSet_singleton w)) z]
  change η (y,z) {w} * κ y {z} = κ y {z} * η (y,z) {w}
  exact mul_comm _ _

/-- The actual history atom, retaining both samples before update. -/
theorem history_atom {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (M : StrategicWorldModel S X A) (y : JointState S X) (b : A) (x : X) (s : S) :
    M.oneStepHistoryKernel y {((b,x),s)} =
      M.generator.action y {b} * M.world (y,b) {x} * M.generator.update ((y,b),x) {s} := by
  rw [StrategicWorldModel.oneStepHistoryKernel, compProd_atom,
    StrategicWorldModel.actionWorldKernel, compProd_atom] <;> rfl

private theorem clock_pair_atom [DecidableEq T] (μ : Measure S2) [IsProbabilityMeasure μ]
    (s : S2) (t u : T) :
    (μ.prod (Measure.dirac t)) {(s,u)} = μ {s} * (if u = t then 1 else 0) := by
  classical
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [Measure.dirac_apply' _ (measurableSet_singleton u)]
  simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  congr 1
  simp only [eq_comm]

/-- Independently attach the next clock using the sampled action and world,
not the old world or a separately sampled action. -/
def attachHistory (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (y : NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T))
    (h : History S0 S1 S2 X A1 A2) : History S0 S1 (S2 × T) X A1 A2 :=
  (h.1,(h.2.1,(h.2.2.1,(h.2.2.2,next ((y,h.1.1),h.1.2)))))

def stripHistory (h : History S0 S1 (S2 × T) X A1 A2) :
    History S0 S1 S2 X A1 A2 :=
  (h.1,(h.2.1,(h.2.2.1,h.2.2.2.1)))

@[simp] theorem strip_attach (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (y : NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T))
    (h : History S0 S1 S2 X A1 A2) :
    stripHistory (attachHistory next y h) = h := rfl

noncomputable def chronologicalHistory
    (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (P : Kernel (WorldInput (GameState S0 S1 S2) X (A1 × A2)) X) [IsMarkovKernel P]
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (y : NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T)) :
    Measure (History S0 S1 (S2 × T) X A1 A2) :=
  (((G.openLoop G.player1 (a (phase y))).toModel P).oneStepHistoryKernel (drop y)).map
    (attachHistory next y)

/-- Every actual lifted history atom has the original action/world/update
mass multiplied by the declared clock indicator. -/
theorem actual_history_atom [DecidableEq T]
    (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (P : Kernel (WorldInput (GameState S0 S1 S2) X (A1 × A2)) X) [IsMarkovKernel P]
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (y : NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T))
    (b : A1 × A2) (x : X) (s0 : S0) (s1 : S1) (s2 : S2) (u : T) :
    ((generator G a next).toModel (PrivateClock.physical P)).oneStepHistoryKernel y
      {((b,x),(s0,(s1,(s2,u))))} =
    ((G.openLoop G.player1 (a (phase y))).toModel P).oneStepHistoryKernel (drop y)
      {((b,x),(s0,(s1,s2)))} * (if u = next ((y,b),x) then 1 else 0) := by
  classical
  let H := generator G a next
  let L := G.openLoop G.player1 (a (phase y))
  have hA : H.toGenerator.action y = L.toGenerator.action (drop y) := by
    rw [TwoPlayerGenerator.toGenerator_action_apply, TwoPlayerGenerator.toGenerator_action_apply]
    rfl
  have hU : H.toGenerator.update ((y,b),x) {(s0,(s1,(s2,u)))} =
      L.toGenerator.update ((drop y,b),x) {(s0,(s1,s2))} *
        (if u = next ((y,b),x) then 1 else 0) := by
    rw [Autonomous.update_atom H, Autonomous.update_atom L]
    letI := (a (phase y)).update_isMarkov
    change G.common ((drop y,b),x) {s0} *
      (G.player1.update ((drop y,b),x) {s1} *
        (((a (phase y)).update ((drop y,b),x)).prod
          (Measure.dirac (next ((y,b),x)))) {(s2,u)}) =
      (G.common ((drop y,b),x) {s0} *
        (G.player1.update ((drop y,b),x) {s1} *
          (a (phase y)).update ((drop y,b),x) {s2})) *
        (if u = next ((y,b),x) then 1 else 0)
    rw [clock_pair_atom]
    ring
  change (H.toModel (PrivateClock.physical P)).oneStepHistoryKernel y _ =
    (L.toModel P).oneStepHistoryKernel (drop y) _ * _
  rw [history_atom, history_atom]
  change H.toGenerator.action y {b} * P (drop y,b) {x} *
      H.toGenerator.update ((y,b),x) {(s0,(s1,(s2,u)))} =
    L.toGenerator.action (drop y) {b} * P (drop y,b) {x} *
      L.toGenerator.update ((drop y,b),x) {(s0,(s1,s2))} *
        (if u = next ((y,b),x) then 1 else 0)
  rw [hA,hU]
  ring

/-- Complete marked one-step measure equality; the sampled action and the
realized world remain in the history while the new phase is attached. -/
theorem actual_endogenous_clock_row
    (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (P : Kernel (WorldInput (GameState S0 S1 S2) X (A1 × A2)) X) [IsMarkovKernel P]
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (y : NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T)) :
    chronologicalHistory G P a next y =
      ((generator G a next).toModel (PrivateClock.physical P)).oneStepHistoryKernel y := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨⟨b,x⟩,s0,s1,s2,u⟩
  let old : History S0 S1 S2 X A1 A2 := ((b,x),(s0,(s1,s2)))
  let new : History S0 S1 (S2 × T) X A1 A2 := ((b,x),(s0,(s1,(s2,u))))
  have hpre : attachHistory next y ⁻¹' ({new} : Set (History S0 S1 (S2 × T) X A1 A2)) =
      if u = next ((y,b),x) then {old} else ∅ := by
    by_cases hu : u = next ((y,b),x)
    · rw [if_pos hu]
      ext q
      change attachHistory next y q = new ↔ q = old
      constructor
      · intro h
        have he := congrArg (stripHistory (T := T)) h
        simpa [new,old,stripHistory,attachHistory] using he
      · intro h
        subst q
        simp [attachHistory,old,new,hu]
    · rw [if_neg hu]
      ext q
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
      intro h
      have he := congrArg (stripHistory (T := T)) h
      have hq : q = old := by simpa [new,old,stripHistory,attachHistory] using he
      subst q
      have hh := congrArg (fun z : History S0 S1 (S2 × T) X A1 A2 => z.2.2.2.2) h
      exact hu hh.symm
  change chronologicalHistory G P a next y {new} = _
  unfold chronologicalHistory
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton new), hpre,
    actual_history_atom]
  by_cases hu : u = next ((y,b),x) <;> simp [hu,old]

/-- Forget only the transient action mark after the update has consumed it.
The clock is retained in the state. This kernel is built from the independent
chronological history above, not from the lifted induced kernel. -/
noncomputable def chronologicalKernel
    (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (P : Kernel (WorldInput (GameState S0 S1 S2) X (A1 × A2)) X) [IsMarkovKernel P]
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T) :
    Kernel (NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T))
      (NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T)) :=
  rows (fun y => (chronologicalHistory G P a next y).map (fun h => (h.2,h.1.2)))

theorem chronologicalKernel_eq_actual
    (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (P : Kernel (WorldInput (GameState S0 S1 S2) X (A1 × A2)) X) [IsMarkovKernel P]
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T) :
    chronologicalKernel G P a next =
      ((generator G a next).toModel (PrivateClock.physical P)).inducedKernel := by
  apply Kernel.ext
  intro y
  change (chronologicalHistory G P a next y).map (fun h => (h.2,h.1.2)) = _
  rw [actual_endogenous_clock_row, StrategicWorldModel.inducedKernel,
    Kernel.map_apply _ (by fun_prop)]

instance chronologicalKernel_isMarkov
    (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (P : Kernel (WorldInput (GameState S0 S1 S2) X (A1 × A2)) X) [IsMarkovKernel P]
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T) :
    IsMarkovKernel (chronologicalKernel G P a next) := by
  rw [chronologicalKernel_eq_actual]
  exact StrategicWorldModel.inducedKernel_isMarkov _

/-- The independent chronological law on the clock-augmented state is the
actual canonical full path law for every initial probability measure. No
Markov claim is made after deleting an endogenous clock. The transient
action-marked full path is a separate extension. -/
theorem endogenous_clock_full_path
    (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (P : Kernel (WorldInput (GameState S0 S1 S2) X (A1 × A2)) X) [IsMarkovKernel P]
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2)
    (next : ClockInput S0 S1 S2 X A1 A2 T → T)
    (μ : Measure (NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T)))
    [IsProbabilityMeasure μ] :
    Chronological.law (fun _ => chronologicalKernel G P a next) μ =
      ((generator G a next).toModel (PrivateClock.physical P)).pathLaw μ := by
  let e : ℕ → NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T) →
      NewState (S0 := S0) (S1 := S1) (S2 := S2) (X := X) (T := T) := fun _ => id
  have he : ∀ n, Measurable (e n) := fun _ => measurable_id
  have hstage : ∀ n y, ((chronologicalKernel G P a next) y).map (e (n+1)) =
      ((generator G a next).toModel (PrivateClock.physical P)).inducedKernel (e n y) := by
    intro n y
    simpa [e,Measure.map_id] using congrArg (fun K : Kernel _ _ => K y)
      (chronologicalKernel_eq_actual G P a next)
  have h := Chronological.map_law_eq_actual (fun _ => chronologicalKernel G P a next)
    ((generator G a next).toModel (PrivateClock.physical P)) e he hstage μ
  have hp : Chronological.pathMap e = id := by funext w n; rfl
  rw [hp,Measure.map_id] at h
  simpa [e,Measure.map_id] using h

/-- For deterministic phase updates, recover the original finite projection
rather than inventing a second schedule theorem. -/
theorem deterministic_projection
    (G : TwoPlayerGenerator S0 S1 S2 X A1 A2)
    (P : Kernel (WorldInput (GameState S0 S1 S2) X (A1 × A2)) X) [IsMarkovKernel P]
    (a : T → PlayerTwoMechanism S0 S1 S2 X A1 A2) (f : T → T) (t : T)
    (μ : Measure (OldState (S0 := S0) (S1 := S1) (S2 := S2) (X := X)))
    [IsProbabilityMeasure μ] :
    (((generator G a (fun i => f (phase i.1.1))).toModel (PrivateClock.physical P)).pathLaw
      (μ.map (lift t))).map (fun w n => drop (w n)) =
      Chronological.law (PrivateClock.scheduledKernel G P a f t) μ := by
  rw [generator_deterministic]
  exact PrivateClock.actual_projection G P a f t μ

end PermanssonResearch.MultiAgent.EndogenousClock
