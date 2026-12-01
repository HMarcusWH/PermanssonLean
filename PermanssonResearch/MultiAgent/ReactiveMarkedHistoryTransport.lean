import PermanssonResearch.MultiAgent.ReactiveMarkedHistoryRows
import PermanssonResearch.MultiAgent.ChronologicalPathLaw
import Mathlib.Probability.ProductMeasure

/-! Actual chronological trace construction, with a separate empty-record tag
at time zero. Every later transition retains the entire original sampled
history, and the original state path is recovered by genuine kernel transport.
The countable product reference is justified from constant actual trace rows. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace PermanssonResearch.MultiAgent.ReactiveMarkedHistory
open PermanssonLean
open MarkedStrategicPathCountermodel (Y)
set_option autoImplicit false
noncomputable section

/-- False tag means empty record; the dummy payload is never read as a
transition. True tag means the original complete sampled history is present. -/
abbrev Trace := JointState Y (Bool × H)

def traceStart (old : Bool) : Trace :=
  (state old,(false,history false false old))

def recordHistory (h : H) : Trace := (nextState h,(true,h))
def traceKey (z : Trace) : Bool := stateKey z.1
def traceMark (z : Trace) : Mark := (_root_.PermanssonResearch.MultiAgent.Autonomous.opponentMark : H → Mark) z.2.2
def recorded (z : Trace) : Prop := z.2.1 = true ∧ z.1 = nextState z.2.2

attribute [local instance] StrategicWorldModel.oneStepHistoryKernel_isMarkov

/-- The transition is defined from the actual source history kernel, not from
the independently generated fair-row reference. -/
def traceKernel (a : Bool) : Kernel Trace Trace :=
  (((model a).oneStepHistoryKernel).comap Prod.fst measurable_fst).map recordHistory

instance traceKernel_isMarkov (a : Bool) : IsMarkovKernel (traceKernel a) := by
  unfold traceKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_of_finite _)

def traceRow (a : Bool) : Measure Trace := (historyRow a).map recordHistory

instance traceRow_isProbability (a : Bool) : IsProbabilityMeasure (traceRow a) := by
  unfold traceRow
  infer_instance

theorem traceKernel_row (a : Bool) (z : Trace) : traceKernel a z = traceRow a := by
  rw [traceKernel,Kernel.map_apply _ (measurable_of_finite recordHistory),
    Kernel.comap_apply,reactive_history_row_actual] <;> rfl

theorem traceKernel_const (a : Bool) : traceKernel a = Kernel.const Trace (traceRow a) := by
  apply Kernel.ext
  intro z
  rw [Kernel.const_apply]
  exact traceKernel_row a z

/-- The state projection of every enriched row is the frozen induced kernel. -/
theorem traceKernel_state_row (a : Bool) (z : Trace) :
    (traceKernel a z).map Prod.fst = (model a).inducedKernel z.1 := by
  rw [traceKernel,Kernel.map_apply _ (measurable_of_finite recordHistory),
    Kernel.comap_apply,Measure.map_map measurable_fst (measurable_of_finite recordHistory),
    StrategicWorldModel.inducedKernel,Kernel.map_apply _ (by fun_prop)] <;> rfl

theorem traceRow_recorded (a : Bool) : traceRow a {z | recorded z} = 1 := by
  rw [traceRow,Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  have he : recordHistory ⁻¹' {z | recorded z} = Set.univ := by
    ext h
    simp [recorded,recordHistory]
  rw [he,measure_univ]

theorem traceRow_mark (a : Bool) : (traceRow a).map traceMark = markRow a := by
  rw [traceRow,Measure.map_map (measurable_of_finite traceMark) (measurable_of_finite recordHistory)]
  change (historyRow a).map (_root_.PermanssonResearch.MultiAgent.Autonomous.opponentMark : H → Mark) = _
  exact historyRow_mark a

theorem traceRow_key (a : Bool) : (traceRow a).map traceKey = fair := by
  rw [traceRow,Measure.map_map (measurable_of_finite traceKey) (measurable_of_finite recordHistory)]
  change (historyRow a).map (markKey ∘ (_root_.PermanssonResearch.MultiAgent.Autonomous.opponentMark : H → Mark)) = fair
  rw [← Measure.map_map (measurable_of_finite markKey) (measurable_of_finite (_root_.PermanssonResearch.MultiAgent.Autonomous.opponentMark : H → Mark)),
    historyRow_mark,markRow_key]

def traceLaw (a old : Bool) : Measure (ℕ → Trace) :=
  Chronological.law (fun _ => traceKernel a) (Measure.dirac (traceStart old))

instance traceLaw_isProbability (a old : Bool) : IsProbabilityMeasure (traceLaw a old) := by
  unfold traceLaw
  infer_instance

def statePath (w : ℕ → Trace) : ℕ → Y := fun n => (w n).1

theorem trace_state_pathLaw_eq (a old : Bool) :
    (traceLaw a old).map statePath = (model a).pathLaw (Measure.dirac (state old)) := by
  have hh := Chronological.map_law_eq_actual
    (fun _ => traceKernel a) (model a) (fun _ => Prod.fst)
    (fun _ => measurable_fst) (fun _ z => traceKernel_state_row a z)
    (Measure.dirac (traceStart old))
  have hp : Chronological.pathMap (fun _ : ℕ => (Prod.fst : Trace → Y)) =
      statePath := by
    funext w n
    rfl
  rw [hp] at hh
  simpa [traceLaw,traceStart,Measure.map_dirac' measurable_fst] using hh

/-- The independent product reference includes the actual fixed start; the
first sampled history is at index one, not index zero. -/
def traceMarginal (a old : Bool) : ℕ → Measure Trace
  | 0 => Measure.dirac (traceStart old)
  | _+1 => traceRow a

instance traceMarginal_isProbability (a old : Bool) (n : ℕ) :
    IsProbabilityMeasure (traceMarginal a old n) := by
  cases n <;> unfold traceMarginal <;> infer_instance

/-- Whole infinite-law correspondence, using pinned Mathlib's independently
constructed countable product and its projective-limit uniqueness theorem. -/
theorem trace_law_product (a old : Bool) :
    traceLaw a old = Measure.infinitePi (traceMarginal a old) := by
  let μ := traceMarginal a old
  letI : ∀ n, IsProbabilityMeasure (μ n) := fun n => traceMarginal_isProbability a old n
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => Trace)
  have hi : ((default : Finset.Iic (0 : ℕ)) : ℕ) = 0 :=
    Nat.le_zero.mp (Finset.mem_Iic.mp (default : Finset.Iic (0 : ℕ)).property)
  have h0 : μ (default : Finset.Iic (0 : ℕ)) = Measure.dirac (traceStart old) := by
    change μ ((default : Finset.Iic (0 : ℕ)) : ℕ) = _
    rw [hi] <;> rfl
  have hp : (Measure.pi (fun i : Finset.Iic (0 : ℕ) => μ i)).map e =
      Measure.dirac (traceStart old) := by
    rw [← h0]
    exact (measurePreserving_piUnique (fun i : Finset.Iic (0 : ℕ) => μ i)).map_eq
  have hzero : (Measure.dirac (traceStart old)).map e.symm =
      Measure.pi (fun i : Finset.Iic (0 : ℕ) => μ i) := by
    rw [← hp,Measure.map_map e.symm.measurable e.measurable]
    simp [Function.comp_def]
  have hκ : Chronological.historyKernel (fun _ => traceKernel a) =
      (fun n => Kernel.const ((i : Finset.Iic n) → Trace) (μ (n+1))) := by
    funext n
    apply Kernel.ext
    intro h
    rw [Chronological.historyKernel,StrategicWorldModel.stationaryHistoryKernel,
      Kernel.comap_apply,traceKernel_row,Kernel.const_apply] <;> rfl
  -- Transport equality with both dependent Markov instances in scope.
  -- Rewriting the kernel family directly inside traj leaves its old instance.
  have htraj (k l : (n : ℕ) → Kernel ((i : Finset.Iic n) → Trace) Trace)
      [∀ n, IsMarkovKernel (k n)] [∀ n, IsMarkovKernel (l n)] (h : k = l) :
      Kernel.trajMeasure (X := fun _ : ℕ => Trace) (Measure.dirac (traceStart old)) k =
        Kernel.trajMeasure (X := fun _ : ℕ => Trace) (Measure.dirac (traceStart old)) l := by
    subst l <;> rfl
  calc
    traceLaw a old =
        Kernel.trajMeasure (X := fun _ : ℕ => Trace) (Measure.dirac (traceStart old))
          (fun n => Kernel.const ((i : Finset.Iic n) → Trace) (μ (n+1))) := by
      unfold traceLaw Chronological.law
      exact htraj _ _ hκ
    _ = Measure.infinitePi (traceMarginal a old) := by
      unfold Kernel.trajMeasure
      change (Kernel.traj (X := fun _ : ℕ => Trace)
        (fun n => Kernel.const ((i : Finset.Iic n) → Trace) (μ (n+1))) 0) ∘ₘ
        ((Measure.dirac (traceStart old)).map e.symm) = _
      rw [hzero]
      change Measure.infinitePiNat (X := fun _ : ℕ => Trace) μ =
        Measure.infinitePi μ
      exact ((Measure.isProjectiveLimit_infinitePi μ).unique
        (Measure.isProjectiveLimit_infinitePiNat μ)).symm

theorem trace_eval (a old : Bool) (n : ℕ) :
    (traceLaw a old).map (fun w => w n) = traceMarginal a old n := by
  rw [trace_law_product,Measure.infinitePi_map_eval]

theorem trace_initial_exact (a old : Bool) :
    (traceLaw a old).map (fun w => w 0) = Measure.dirac (traceStart old) :=
  trace_eval a old 0

theorem recorded_transition_consistent (a old : Bool) (n : ℕ) :
    traceLaw a old {w | recorded (w (n+1))} = 1 := by
  change traceLaw a old ((fun w => w (n+1)) ⁻¹' {z | recorded z}) = 1
  rw [← Measure.map_apply (measurable_pi_apply (n+1)) MeasurableSet.of_discrete,trace_eval]
  exact traceRow_recorded a

/-- Reindex by the injective successor map, on the full product measure.
The proof checks all finite measurable boxes, so it is not merely a
coordinate-marginal identity. -/
theorem map_succ_infinitePi {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)]
    (f : E → F) (hf : Measurable f) :
    (Measure.infinitePi μ).map (fun w n => f (w (n+1))) =
      Measure.infinitePi (fun n => (μ (n+1)).map f) := by
  classical
  have hm : Measurable (fun (w : ℕ → E) n => f (w (n+1))) :=
    Measurable.of_eval (fun n => hf.comp (measurable_pi_apply (n+1)))
  apply Measure.eq_infinitePi
  intro s t ht
  let e : ℕ ↪ ℕ := ⟨fun n => n+1, fun _ _ h => Nat.succ.inj h⟩
  let u : ℕ → Set E := fun n => f ⁻¹' t (n-1)
  have he : (fun (w : ℕ → E) n => f (w (n+1))) ⁻¹'
      ((s : Set ℕ).pi t) = ((s.map e : Finset ℕ) : Set ℕ).pi u := by
    ext w
    change (∀ i ∈ s, f (w (i+1)) ∈ t i) ↔
      (∀ j ∈ s.map e, w j ∈ u j)
    constructor
    · intro hw j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      change f (w (i+1)) ∈ t i
      exact hw i hi
    · intro hw i hi
      have hh := hw (e i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
      change f (w (i+1)) ∈ t i at hh
      exact hh
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)),
    he,Measure.infinitePi_pi μ (fun i _ => hf (ht (i-1))),Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.map_apply hf (ht i)]
  change (μ (i+1)) (f ⁻¹' t i) = (μ (i+1)) (f ⁻¹' t i)
  rfl

def markStream (w : ℕ → Trace) : ℕ → Mark := fun n => traceMark (w (n+1))

theorem measurable_markStream : Measurable markStream :=
  Measurable.of_eval (fun n => (measurable_of_finite traceMark).comp (measurable_pi_apply (n+1)))

def markedLaw (a old : Bool) : Measure (ℕ → Mark) :=
  (traceLaw a old).map markStream

instance markedLaw_isProbability (a old : Bool) : IsProbabilityMeasure (markedLaw a old) := by
  unfold markedLaw
  infer_instance

theorem reactive_marked_pathLaw_eq (a old : Bool) :
    markedLaw a old = Measure.infinitePi (fun _ : ℕ => markRow a) := by
  unfold markedLaw markStream
  rw [trace_law_product,map_succ_infinitePi _ traceMark (measurable_of_finite _)]
  congr 1
  funext n
  exact traceRow_mark a

theorem markedLaw_eval (a old : Bool) (n : ℕ) :
    (markedLaw a old).map (fun w => w n) = markRow a := by
  rw [reactive_marked_pathLaw_eq,Measure.infinitePi_map_eval]

end
end PermanssonResearch.MultiAgent.ReactiveMarkedHistory
