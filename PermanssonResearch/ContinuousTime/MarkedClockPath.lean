import PermanssonResearch.ContinuousTime.InfiniteEvaluation
import PermanssonLean.Quotient.PathLaw

/-! Record the sampled action on the next strategic coordinate before
   projecting it away. The original update sees the actual sampled action.
   Coordinate zero of the record is initialization, never a tick. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory ProbabilityTheory Set PermanssonLean

variable {S X A : Type*} [Fintype S] [Fintype X] [Fintype A]
  [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass X] [MeasurableSingletonClass A]

def forgetMark (y : JointState (S × A) X) : JointState S X := (y.1.1, y.2)

private def dropInput (z : WorldInput (S × A) X A) : WorldInput S X A := (forgetMark z.1, z.2)

private def oldInput (z : UpdateInput (S × A) X A) : UpdateInput S X A := (dropInput z.1, z.2)

private noncomputable def recordUpdate (M : StrategicWorldModel S X A) :
    Kernel (UpdateInput (S × A) X A) (S × A) where
  toFun z := (M.generator.update (oldInput z)).map (fun s => (s, z.1.2))
  measurable' := Measurable.of_discrete

private instance (M : StrategicWorldModel S X A) : IsMarkovKernel (recordUpdate M) := by
  let : IsMarkovKernel M.generator.update := M.generator.update_isMarkov
  constructor
  intro z
  change IsProbabilityMeasure ((M.generator.update (oldInput z)).map (fun s => (s, z.1.2)))
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

noncomputable def markedModel (M : StrategicWorldModel S X A) : StrategicWorldModel (S × A) X A where
  generator := {
    action := M.generator.action.comap forgetMark Measurable.of_discrete
    action_isMarkov := by let := M.generator.action_isMarkov; infer_instance
    update := recordUpdate M
    update_isMarkov := inferInstance }
  world := M.world.comap dropInput Measurable.of_discrete
  world_isMarkov := by let := M.world_isMarkov; infer_instance

private def markProjection (a₀ : A) : TypeRespectingStateCompression (S × A) X S X :=
  ⟨Prod.fst, id, measurable_fst, measurable_id, fun s => ⟨(s,a₀),rfl⟩, Function.surjective_id⟩

private theorem marks_intertwine (M : StrategicWorldModel S X A) (a₀ : A) :
    KernelIntertwines (markProjection (S := S) (X := X) a₀) (markedModel M).inducedKernel M.inducedKernel := by
  let q := markProjection (S := S) (X := X) a₀
  apply Kernel.ext
  intro y
  apply Measure.ext
  intro D hD
  rw [Kernel.map_apply' _ q.stateMap_measurable _ hD, Kernel.comap_apply,
    StrategicWorldModel.inducedKernel_apply _ _ (q.stateMap_measurable hD),
    StrategicWorldModel.inducedKernel_apply _ _ hD]
  apply lintegral_congr
  intro a
  apply lintegral_congr
  intro x'
  change ((M.generator.update ((forgetMark y,a),x')).map (fun s => (s,a)))
    {sa | ((sa, x') : JointState (S × A) X) ∈ q.stateMap ⁻¹' D} = _
  rw [Measure.map_apply (by fun_prop) MeasurableSet.of_discrete]
  rfl

/-- The newly recorded coordinate has exactly the original action law at
    the current visible state. It is not reconstructed from the visible jump. -/
theorem recorded_action_row (M : StrategicWorldModel S X A) (y : JointState (S × A) X)
    {D : Set A} (hD : MeasurableSet D) :
    (markedModel M).inducedKernel y {z | z.1.2 ∈ D} = M.generator.action (forgetMark y) D := by
  let : IsMarkovKernel M.generator.update := M.generator.update_isMarkov
  let : IsMarkovKernel M.world := M.world_isMarkov
  rw [StrategicWorldModel.inducedKernel_apply _ _ MeasurableSet.of_discrete]
  change (∫⁻ a, ∫⁻ x', ((M.generator.update ((forgetMark y,a),x')).map (fun s => (s,a)))
    {sa | sa.2 ∈ D} ∂M.world (forgetMark y,a) ∂M.generator.action (forgetMark y)) = _
  have inner (a : A) (x' : X) :
      ((M.generator.update ((forgetMark y,a),x')).map (fun s => (s,a))) {sa | sa.2 ∈ D} =
        D.indicator 1 a := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.of_discrete]
    by_cases h : a ∈ D <;> simp [Set.preimage, Set.indicator, h]
  simp_rw [inner]
  simpa using (lintegral_indicator_one (μ := M.generator.action (forgetMark y)) hD)

/-- Equality of full clock/skeleton measures after erasing recorded actions,
    including events depending on the entire uniform clock. -/
theorem marked_clock_projection (M : StrategicWorldModel S X A) (a₀ : A)
    (μ : Measure (JointState (S × A) X)) [IsProbabilityMeasure μ] :
    (clockSkeletonLaw (markedModel M) μ).map
      (fun p => (p.1, fun n => forgetMark (p.2 n))) =
      clockSkeletonLaw M (μ.map forgetMark) := by
  let q := markProjection (S := S) (X := X) a₀
  have H := StrategicWorldModel.pathLaw_map_eq_of_kernelIntertwines q (markedModel M) M (marks_intertwine M a₀) μ
  have hp := Measure.map_prod_map uniformSequence ((markedModel M).pathLaw μ) measurable_id q.pathMap_measurable
  unfold clockSkeletonLaw
  change (uniformSequence.prod ((markedModel M).pathLaw μ)).map (Prod.map id q.pathMap) = _
  rw [← hp, H, Measure.map_id]
  rfl

/-- Read the action of virtual tick n+1 from the just-updated state.
    Elapsed time can reveal arbitrarily many virtual ticks even at a constant
    visible state. -/
def recordedTick (z : ℕ → JointState (S × A) X) (n : ℕ) := (z (n+1)).1.2

theorem same_states_different_marks (c : ArrivalClock) :
    let z := fun a : Bool => fun _ : ℕ => ((((),a),()) : JointState (Unit × Bool) Unit)
    (∀ t, forgetMark (c.eval (z true) t) = forgetMark (c.eval (z false) t)) ∧
      ∀ n, recordedTick (z true) n ≠ recordedTick (z false) n := by
  exact ⟨fun _ => rfl, fun _ => Bool.noConfusion⟩

theorem no_deterministic_tick_cap (r : PositiveRate) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    0 < uniformSequence {u | N < (clockOf r u).count t} := by
  have hp : 0 < weight (r.val*t) (N+1) := by
    unfold weight
    have := r.pos
    positivity
  apply lt_of_lt_of_le ((ENNReal.ofReal_pos.mpr hp)) _
  rw [← poisson_count_atom r (N+1) ht.le]
  exact measure_mono fun u (h : (clockOf r u).count t = N+1) => by
    change N < (clockOf r u).count t
    omega

end PermanssonResearch.ContinuousTime
