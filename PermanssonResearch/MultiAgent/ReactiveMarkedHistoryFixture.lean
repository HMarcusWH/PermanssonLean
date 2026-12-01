import PermanssonResearch.MultiAgent.ReactiveMarkedHistoryTransport
import PermanssonResearch.MultiAgent.M02ActualMarkedHistoryFixture
import PermanssonLean.Probability.TotalVariation

/-! Exact arbitrary-prefix and whole-path comparisons of the actual neutral
Boolean trace. Equal unmarked streams do not supply a strict autonomy premise.
The old-key mutation and distinct-strict-mechanism comparison are separate. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace PermanssonResearch.MultiAgent.ReactiveMarkedHistory
open PermanssonLean PermanssonResearch.MultiAgent
set_option autoImplicit false
noncomputable section

def prefixEvent (n : ℕ) (m : ℕ → Mark) : Set (ℕ → Mark) :=
  ((Finset.range n : Finset ℕ) : Set ℕ).pi (fun i => {m i})

theorem measurable_prefixEvent (n : ℕ) (m : ℕ → Mark) :
    MeasurableSet (prefixEvent n m) :=
  MeasurableSet.pi (Finset.range n).countable_toSet (fun i _ => measurableSet_singleton (m i))

/-- Arbitrary finite words, including impossible words and the empty word,
as events of the actual infinite marked path law. -/
theorem reactive_marked_prefix_atom (a old : Bool) (n : ℕ) (m : ℕ → Mark) :
    markedLaw a old (prefixEvent n m) =
      ∏ i ∈ Finset.range n, markRow a {m i} := by
  rw [reactive_marked_pathLaw_eq,prefixEvent,Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (m i))]

theorem reference_mark_atom (a : Bool) (m : Mark) :
    markRow a {m} = ENNReal.ofReal ((_root_.PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel.actualMarkedAtom a m.1 m.2.2 : ℚ) : ℝ) := by
  rcases m with ⟨b,u,k⟩
  cases u
  change markRow a {mark b k} = ENNReal.ofReal ((_root_.PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel.actualMarkedAtom a b k : ℚ) : ℝ)
  rw [markRow_atom,fair_atom]
  cases a <;> cases b <;> cases k <;> norm_num [_root_.PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel.actualMarkedAtom,_root_.PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel.markedNextKey,mark]

theorem reactive_marked_prefix_reference (a old : Bool) (n : ℕ) (m : ℕ → Mark) :
    markedLaw a old (prefixEvent n m) =
      ∏ i ∈ Finset.range n, ENNReal.ofReal ((_root_.PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel.actualMarkedAtom a (m i).1 (m i).2.2 : ℚ) : ℝ) := by
  rw [reactive_marked_prefix_atom]
  apply Finset.prod_congr rfl
  intro i _
  exact reference_mark_atom a (m i)

theorem empty_marked_prefix (a old : Bool) (m : ℕ → Mark) :
    markedLaw a old (prefixEvent 0 m) = 1 := by
  rw [reactive_marked_prefix_atom]
  simp

/-- Read the unmarked key from the retained mark, after each transition. -/
def postKeyLaw (a old : Bool) : Measure (ℕ → Bool) :=
  (markedLaw a old).map (fun w n => markKey (w n))

instance postKeyLaw_isProbability (a old : Bool) : IsProbabilityMeasure (postKeyLaw a old) := by
  unfold postKeyLaw
  infer_instance

theorem postKeyLaw_product (a old : Bool) :
    postKeyLaw a old = Measure.infinitePi (fun _ : ℕ => fair) := by
  rw [postKeyLaw,reactive_marked_pathLaw_eq,
    Measure.infinitePi_map_pi _ (fun _ => measurable_of_finite markKey)]
  congr 1
  funext n
  exact markRow_key a

theorem unmarked_stream_laws_equal (old : Bool) :
    postKeyLaw false old = postKeyLaw true old := by
  rw [postKeyLaw_product,postKeyLaw_product]

/-- The complete key path, INCLUDING the original time-zero key. -/
def keyLaw (a old : Bool) : Measure (ℕ → Bool) :=
  (traceLaw a old).map (fun w n => traceKey (w n))

def keyMarginal (old : Bool) : ℕ → Measure Bool
  | 0 => Measure.dirac old
  | _+1 => fair

instance keyMarginal_isProbability (old : Bool) (n : ℕ) :
    IsProbabilityMeasure (keyMarginal old n) := by
  cases n <;> unfold keyMarginal <;> infer_instance

theorem keyLaw_product (a old : Bool) :
    keyLaw a old = Measure.infinitePi (keyMarginal old) := by
  rw [keyLaw,trace_law_product,
    Measure.infinitePi_map_pi _ (fun _ => measurable_of_finite traceKey)]
  congr 1
  funext n
  cases n with
  | zero =>
      change (Measure.dirac (traceStart old)).map traceKey = Measure.dirac old
      rw [Measure.map_dirac' (measurable_of_finite traceKey)] <;> rfl
  | succ n => exact traceRow_key a

theorem full_key_path_laws_equal (old : Bool) : keyLaw false old = keyLaw true old := by
  rw [keyLaw_product,keyLaw_product]

theorem keyLaw_original (a old : Bool) :
    keyLaw a old =
      ((model a).pathLaw (Measure.dirac (state old))).map (fun w n => stateKey (w n)) := by
  rw [← trace_state_pathLaw_eq]
  have hstate : Measurable statePath := by
    apply Measurable.of_eval
    intro n
    change Measurable (fun w : ℕ → Trace => (w n).1)
    exact measurable_fst.comp (measurable_pi_apply n)
  have hkey : Measurable (fun
      (w : ℕ → _root_.PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel.Y) n => stateKey (w n)) := by
    apply Measurable.of_eval
    intro n
    exact (measurable_of_finite stateKey).comp (measurable_pi_apply n)
  rw [Measure.map_map hkey hstate] <;> rfl

theorem initial_key_preserved (a old : Bool) :
    (keyLaw a old).map (fun w => w 0) = Measure.dirac old := by
  rw [keyLaw_product,Measure.infinitePi_map_eval] <;> rfl

def diagonalSet : Set Mark := {m | m.1 = m.2.2}
def diagonalEvent : Set (ℕ → Mark) := (fun w => w 0) ⁻¹' diagonalSet

theorem measurable_diagonalEvent : MeasurableSet diagonalEvent :=
  MeasurableSet.of_discrete.preimage (measurable_pi_apply 0)

theorem aligned_row_diagonal : markRow false diagonalSet = 1 := by
  rw [markRow,Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  have he : markFn false ⁻¹' diagonalSet = Set.univ := by
    ext b
    cases b <;> simp [markFn,mark,diagonalSet,_root_.PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel.markedNextKey]
  rw [he,measure_univ]

theorem crossed_row_diagonal : markRow true diagonalSet = 0 := by
  rw [markRow,Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]
  have he : markFn true ⁻¹' diagonalSet = ∅ := by
    ext b
    cases b <;> simp [markFn,mark,diagonalSet,_root_.PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel.markedNextKey]
  rw [he,measure_empty]

theorem marked_diagonal_event_mass (old : Bool) :
    markedLaw false old diagonalEvent = 1 ∧ markedLaw true old diagonalEvent = 0 := by
  constructor
  · rw [diagonalEvent,← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,markedLaw_eval]
    exact aligned_row_diagonal
  · rw [diagonalEvent,← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,markedLaw_eval]
    exact crossed_row_diagonal

theorem marked_stream_ne (old : Bool) : markedLaw false old ≠ markedLaw true old := by
  intro h
  have he := congrArg (fun μ : Measure (ℕ → Mark) => μ diagonalEvent) h
  rw [(marked_diagonal_event_mass old).1,(marked_diagonal_event_mass old).2] at he
  exact one_ne_zero he

theorem marked_stream_tv_one (old : Bool) :
    _root_.PermanssonLean.ProbabilitySupport.eventTotalVariation (markedLaw false old) (markedLaw true old) = 1 := by
  apply le_antisymm (_root_.PermanssonLean.ProbabilitySupport.eventTotalVariation_le_one _ _)
  have h := _root_.PermanssonLean.ProbabilitySupport.abs_measureReal_sub_le_eventTotalVariation
    (markedLaw false old) (markedLaw true old) measurable_diagonalEvent
  simpa [Measure.real,(marked_diagonal_event_mass old).1,(marked_diagonal_event_mass old).2] using h

theorem unmarked_stream_tv_zero (old : Bool) :
    _root_.PermanssonLean.ProbabilitySupport.eventTotalVariation (postKeyLaw false old) (postKeyLaw true old) = 0 := by
  rw [unmarked_stream_laws_equal]
  exact _root_.PermanssonLean.ProbabilitySupport.eventTotalVariation_self _

theorem no_unmarked_separating_event (old : Bool) :
    ¬ ∃ E : Set (ℕ → Bool), postKeyLaw false old E = 1 ∧ postKeyLaw true old E = 0 := by
  rintro ⟨E,h0,h1⟩
  rw [unmarked_stream_laws_equal] at h0
  exact one_ne_zero (h0.symm.trans h1)

theorem different_strict_mechanisms :
    M02ActualMarkedHistoryFixture.strictAnchor false ≠ M02ActualMarkedHistoryFixture.strictAnchor true := by
  intro h
  exact M02ActualMarkedHistoryFixture.update_mechanisms_differ
    (congrArg (fun p : PlayerTwoMechanism Unit Unit Bool Unit Bool Bool =>
      p.update (_root_.PermanssonResearch.MultiAgent.MarkedStrategicPathCountermodel.sourceInput false false false)) h)

/-- Explicit chronology mutant: keep the actual sampled action but read the
OLD key. The separating first-key event is measured on the real trace. -/
def oldKeyMarkStream (w : ℕ → Trace) : ℕ → Mark :=
  fun n => mark (traceMark (w (n+1))).1 (traceKey (w n))

theorem measurable_oldKeyMarkStream : Measurable oldKeyMarkStream := by
  apply Measurable.of_eval
  intro n
  let pairAt : (ℕ → Trace) → Trace × Trace := fun w => (w (n+1), w n)
  let readMark : Trace × Trace → Mark := fun p =>
    mark (traceMark p.1).1 (traceKey p.2)
  have hpair : Measurable pairAt := by
    change Measurable (fun w : ℕ → Trace => (w (n+1), w n))
    exact (measurable_pi_apply (n+1)).prodMk (measurable_pi_apply n)
  have hread : Measurable readMark := measurable_of_finite readMark
  change Measurable (readMark ∘ pairAt)
  exact hread.comp hpair

def oldKeyMarkedLaw (a old : Bool) : Measure (ℕ → Mark) :=
  (traceLaw a old).map oldKeyMarkStream

def firstKeyTrueEvent : Set (ℕ → Mark) :=
  (fun w => w 0) ⁻¹' (markKey ⁻¹' ({true} : Set Bool))

theorem measurable_firstKeyTrueEvent : MeasurableSet firstKeyTrueEvent :=
  ((measurableSet_singleton true).preimage (measurable_of_finite markKey)).preimage (measurable_pi_apply 0)

theorem marked_first_key_true (a old : Bool) :
    markedLaw a old firstKeyTrueEvent = ENNReal.ofReal (1/2 : ℝ) := by
  rw [firstKeyTrueEvent,← Measure.map_apply (measurable_pi_apply 0)
    ((measurableSet_singleton true).preimage (measurable_of_finite markKey)),
    markedLaw_eval,← Measure.map_apply (measurable_of_finite markKey) (measurableSet_singleton true),
    markRow_key,fair_atom]

theorem old_key_first_true_zero (a : Bool) :
    oldKeyMarkedLaw a false firstKeyTrueEvent = 0 := by
  rw [oldKeyMarkedLaw,Measure.map_apply measurable_oldKeyMarkStream measurable_firstKeyTrueEvent]
  change traceLaw a false ((fun w => w 0) ⁻¹' (traceKey ⁻¹' ({true} : Set Bool))) = 0
  rw [← Measure.map_apply (measurable_pi_apply 0)
    ((measurableSet_singleton true).preimage (measurable_of_finite traceKey)),
    trace_initial_exact,← Measure.map_apply (measurable_of_finite traceKey) (measurableSet_singleton true),
    Measure.map_dirac' (measurable_of_finite traceKey)]
  simp [traceStart,traceKey,stateKey,state,Measure.dirac_apply']

theorem old_key_marked_law_ne (a : Bool) :
    markedLaw a false ≠ oldKeyMarkedLaw a false := by
  intro h
  have he := congrArg (fun μ : Measure (ℕ → Mark) => μ firstKeyTrueEvent) h
  rw [marked_first_key_true,old_key_first_true_zero] at he
  norm_num at he

end
end PermanssonResearch.MultiAgent.ReactiveMarkedHistory
