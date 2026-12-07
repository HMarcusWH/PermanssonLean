import PermanssonResearch.ReverseSolver.BeliefMonitor
import PermanssonResearch.ReverseSolver.MonitorEventOptimality
import PermanssonResearch.ReverseSolver.FirstEntryMonitor
import Mathlib.Tactic

/-!
# R5a — literal residence events under actual observation-history laws

Reuse the controlled finite kernel, hidden monitor, common legal menu and
chronological observation-history law. The monitor reward is linked to an
independently specified physical-word event, including time zero. Retryable
and first-ever entry are distinct. This is the research action/transition/
observation chronology, not the application's observe-initial-state-first
chronology.
-/

namespace PermanssonResearch.Composition

open PermanssonResearch.ReverseSolver
open ControlledKernel Belief FiniteMonitor
open MeasureTheory

set_option autoImplicit false

section Trace

variable {C : Type*} {n : ℕ}

def retryEvent (G : Fin n → Prop) [DecidablePred G] (m : ℕ)
    (y : Fin n) (xs : List (C × Fin n)) : Bool :=
  Residence.hasRun G (m+1) (y :: xs.map Prod.snd)

def firstEvent (G : Fin n → Prop) [DecidablePred G] (T m : ℕ)
    (y : Fin n) (xs : List (C × Fin n)) : Bool :=
  firstEntryTest G T (m+1) 0 (y :: xs.map Prod.snd)

/-- A retryable block at horizon T+m begins by T. No endpoint-only
interpretation, and no omission of the initial observation. -/
theorem retry_event_deadline (G : Fin n → Prop) [DecidablePred G]
    (T m : ℕ) (y : Fin n) (xs : List (C × Fin n)) (hx : xs.length = T+m) :
    retryEvent G m y xs = true ↔
      ∃ pre block post, y :: xs.map Prod.snd = pre ++ block ++ post ∧
        pre.length ≤ T ∧ block.length = m+1 ∧ ∀ z ∈ block, G z := by
  rw [retryEvent, Residence.hasRun_iff_block]
  constructor
  · rintro ⟨pre, block, post, he, hl, ha⟩
    have hw := congrArg List.length he
    simp only [List.length_cons, List.length_map, List.length_append, hl, hx] at hw
    exact ⟨pre, block, post, he, by omega, hl, ha⟩
  · rintro ⟨pre, block, post, he, _, hl, ha⟩
    exact ⟨pre, block, post, he, hl, ha⟩

theorem first_event_deadline (G : Fin n → Prop) [DecidablePred G]
    (T m : ℕ) (y : Fin n) (xs : List (C × Fin n)) :
    firstEvent G T m y xs = true ↔
      ∃ pre block post, y :: xs.map Prod.snd = pre ++ block ++ post ∧
        pre.length ≤ T ∧ (∀ z ∈ pre, ¬ G z) ∧
        block.length = m+1 ∧ ∀ z ∈ block, G z := by
  simpa only [firstEvent, Nat.zero_add] using
    (firstEntryTest_iff_block G T m 0 (y :: xs.map Prod.snd))

/-- The first-entry monitor's update at transition t reads physical time t+1. -/
theorem observationRun_first (G : Fin n → Prop) [DecidablePred G]
    (T m t : ℕ) (q : FirstState m) (xs : List (Fin n)) :
    observationRun (firstEntryMonitor G T m) t q xs =
      firstRun G T m (t+1) q xs := by
  induction xs generalizing t q with
  | nil => rfl
  | cons z xs ih => exact ih _ _

variable [DecidableEq C] [Fintype C]

theorem retry_trace_accept (G : Fin n → Prop) [DecidablePred G]
    (m : ℕ) (y : Fin n) (xs : List (C × Fin n)) :
    (compactResidenceMonitor G m).accept
      (FiniteMonitor.run (compactResidenceMonitor G m).toMonitor 0 y
        ((compactResidenceMonitor G m).initial y) xs).2 = retryEvent G m y xs := by
  rw [run_observation_second, observationRun_residence]
  exact (residenceScan_invariant G m (y :: xs.map Prod.snd)).2

theorem first_trace_accept (G : Fin n → Prop) [DecidablePred G]
    (T m : ℕ) (y : Fin n) (xs : List (C × Fin n)) :
    (firstEntryMonitor G T m).accept
      (FiniteMonitor.run (firstEntryMonitor G T m).toMonitor 0 y
        ((firstEntryMonitor G T m).initial y) xs).2 = firstEvent G T m y xs := by
  rw [run_observation_second, observationRun_first]
  change decide (firstRun G T m 0 .waiting (y :: xs.map Prod.snd) = .succeeded) = _
  simpa only [firstCompletion, firstEvent] using
    (firstRun_correct G T m 0 .waiting (y :: xs.map Prod.snd))

inductive ResidenceMode where
  | retryable
  | firstEntry
  deriving DecidableEq

def traceEvent (mode : ResidenceMode) (G : Fin n → Prop) [DecidablePred G]
    (T m : ℕ) (y : Fin n) (xs : List (C × Fin n)) : Bool :=
  match mode with
  | .retryable => retryEvent G m y xs
  | .firstEntry => firstEvent G T m y xs

def checkTraceEvent (mode : ResidenceMode) (G : Fin n → Prop) [DecidablePred G]
    (T m : ℕ) (y : Fin n) (xs : List (C × Fin n)) (claimed : Bool) : Bool :=
  decide (xs.length = T+m) && decide (traceEvent mode G T m y xs = claimed)

theorem checkTraceEvent_sound (mode : ResidenceMode) (G : Fin n → Prop) [DecidablePred G]
    (T m : ℕ) (y : Fin n) (xs : List (C × Fin n)) (claimed : Bool)
    (h : checkTraceEvent mode G T m y xs claimed = true) :
    xs.length = T+m ∧ traceEvent mode G T m y xs = claimed := by
  simpa only [checkTraceEvent, Bool.and_eq_true, decide_eq_true_eq] using h

theorem checked_retry_trace (G : Fin n → Prop) [DecidablePred G]
    (T m : ℕ) (y : Fin n) (xs : List (C × Fin n)) (claimed : Bool)
    (h : checkTraceEvent .retryable G T m y xs claimed = true) :
    (compactResidenceMonitor G m).accept
      (FiniteMonitor.run (compactResidenceMonitor G m).toMonitor 0 y
        ((compactResidenceMonitor G m).initial y) xs).2 = claimed :=
  (retry_trace_accept G m y xs).trans
    (checkTraceEvent_sound .retryable G T m y xs claimed h).2

theorem checked_first_trace (G : Fin n → Prop) [DecidablePred G]
    (T m : ℕ) (y : Fin n) (xs : List (C × Fin n)) (claimed : Bool)
    (h : checkTraceEvent .firstEntry G T m y xs claimed = true) :
    (firstEntryMonitor G T m).accept
      (FiniteMonitor.run (firstEntryMonitor G T m).toMonitor 0 y
        ((firstEntryMonitor G T m).initial y) xs).2 = claimed :=
  (first_trace_accept G T m y xs).trans
    (checkTraceEvent_sound .firstEntry G T m y xs claimed h).2

end Trace

section Binding

variable {C S : Type*} [DecidableEq C] [Fintype C] {n : ℕ}

/-- An explicit proof of event semantics, not an asserted equality of solver
outputs. The run is on the physical state/control trace, not noisy readouts. -/
def TraceEventBinding (η : Monitor C n S)
    (event : Fin n → List (C × Fin n) → Bool) : Prop :=
  ∀ y xs, monitoredReward η (FiniteMonitor.run η 0 y (η.initial y) xs) =
    (if event y xs then (1 : ℝ) else 0)

theorem retry_trace_binding (G : Fin n → Prop) [DecidablePred G] (m : ℕ) :
    TraceEventBinding (C := C) (compactResidenceMonitor G m).toMonitor
      (retryEvent G m) := by
  intro y xs
  change ((if (compactResidenceMonitor G m).accept
    (FiniteMonitor.run (compactResidenceMonitor G m).toMonitor 0 y
      ((compactResidenceMonitor G m).initial y) xs).2 then (1 : ℚ) else 0) : ℝ) =
    (if retryEvent G m y xs then 1 else 0)
  rw [retry_trace_accept]
  split_ifs <;> norm_num

theorem first_trace_binding (G : Fin n → Prop) [DecidablePred G] (T m : ℕ) :
    TraceEventBinding (C := C) (firstEntryMonitor G T m).toMonitor
      (firstEvent G T m) := by
  intro y xs
  change ((if (firstEntryMonitor G T m).accept
    (FiniteMonitor.run (firstEntryMonitor G T m).toMonitor 0 y
      ((firstEntryMonitor G T m).initial y) xs).2 then (1 : ℚ) else 0) : ℝ) =
    (if firstEvent G T m y xs then 1 else 0)
  rw [first_trace_accept]
  split_ifs <;> norm_num

end Binding

noncomputable section
open scoped Classical

variable {C D S O : Type*} [DecidableEq C] [Fintype C] [Fintype D]
  [Fintype S] [Fintype O] [Nonempty D] [MeasurableSpace S]
  [MeasurableSingletonClass S] {n : ℕ}

def literalHistoryProbability (sys : FiniteControlSystem C n) (η : Monitor C n S)
    (menu : CommonMenu sys D) (obs : ℕ → (Fin n × S) → D → Distribution O)
    (default : Distribution (Fin n × S)) (μ : Distribution (Fin n))
    (event : Fin n → List (C × Fin n) → Bool) (r : ℕ) (π : Behavioral D O r) : ℝ :=
  ∫ q, (if event q.1.1 (physicalTrace sys menu r q.2) then (1 : ℝ) else 0)
    ∂((monitoredModel sys η menu obs default).chronologicalLaw r 0
      (monitoredInitial η μ) π).pmf.toMeasure

/-- Compose the actual monitored-law correspondence with a proved literal
trace event. No extra hidden information is given to the controller. -/
theorem literal_history_eq_reward (sys : FiniteControlSystem C n) (η : Monitor C n S)
    (menu : CommonMenu sys D) (obs : ℕ → (Fin n × S) → D → Distribution O)
    (default : Distribution (Fin n × S)) (μ : Distribution (Fin n))
    (event : Fin n → List (C × Fin n) → Bool) (r : ℕ) (π : Behavioral D O r)
    (h : TraceEventBinding η event) :
    (∫ q, monitoredReward η (Model.terminal r q.1 q.2)
      ∂((monitoredModel sys η menu obs default).chronologicalLaw r 0
        (monitoredInitial η μ) π).pmf.toMeasure) =
      literalHistoryProbability sys η menu obs default μ event r π := by
  unfold TraceEventBinding at h
  rw [monitored_initial_integral_eq_history sys η menu obs default μ r 0 π]
  simp only [literalHistoryProbability, h]

def HistoryOptimality (sys : FiniteControlSystem C n) (η : Monitor C n S)
    (menu : CommonMenu sys D) (obs : ℕ → (Fin n × S) → D → Distribution O)
    (default : Distribution (Fin n × S)) (μ : Distribution (Fin n))
    (event : Fin n → List (C × Fin n) → Bool) (r : ℕ) : Prop :=
  (∀ π : Behavioral D O r,
    literalHistoryProbability sys η menu obs default μ event r π ≤
      (monitoredModel sys η menu obs default).value (monitoredReward η) r 0
        (monitoredInitial η μ)) ∧
  literalHistoryProbability sys η menu obs default μ event r
    (((monitoredModel sys η menu obs default).optimalTree (monitoredReward η) r 0
      (monitoredInitial η μ)).behavioral r) =
    (monitoredModel sys η menu obs default).value (monitoredReward η) r 0
      (monitoredInitial η μ)

theorem history_optimality_of_trace_binding
    (sys : FiniteControlSystem C n) (η : Monitor C n S)
    (menu : CommonMenu sys D) (obs : ℕ → (Fin n × S) → D → Distribution O)
    (default : Distribution (Fin n × S)) (μ : Distribution (Fin n))
    (event : Fin n → List (C × Fin n) → Bool) (r : ℕ)
    (h : TraceEventBinding η event) :
    HistoryOptimality sys η menu obs default μ event r := by
  unfold TraceEventBinding at h
  unfold HistoryOptimality
  constructor
  · intro π
    simpa only [literalHistoryProbability, h] using
      (monitored_history_dominated sys η menu obs default μ r 0 π)
  · simpa only [literalHistoryProbability, h] using
      (monitored_history_attained sys η menu obs default μ r 0)

theorem retry_history_optimal
    (G : Fin n → Prop) [DecidablePred G] (T m : ℕ)
    [MeasurableSpace (ResidenceState m)] [MeasurableSingletonClass (ResidenceState m)]
    (sys : FiniteControlSystem C n) (menu : CommonMenu sys D)
    (obs : ℕ → (Fin n × ResidenceState m) → D → Distribution O)
    (default : Distribution (Fin n × ResidenceState m)) (μ : Distribution (Fin n)) :
    HistoryOptimality sys (compactResidenceMonitor G m).toMonitor menu obs default μ
      (retryEvent G m) (T+m) :=
  history_optimality_of_trace_binding sys _ menu obs default μ _ (T+m)
    (retry_trace_binding G m)

theorem first_history_optimal
    (G : Fin n → Prop) [DecidablePred G] (T m : ℕ)
    [MeasurableSpace (FirstState m)] [MeasurableSingletonClass (FirstState m)]
    (sys : FiniteControlSystem C n) (menu : CommonMenu sys D)
    (obs : ℕ → (Fin n × FirstState m) → D → Distribution O)
    (default : Distribution (Fin n × FirstState m)) (μ : Distribution (Fin n)) :
    HistoryOptimality sys (firstEntryMonitor G T m).toMonitor menu obs default μ
      (firstEvent G T m) (T+m) :=
  history_optimality_of_trace_binding sys _ menu obs default μ _ (T+m)
    (first_trace_binding G T m)

end
end PermanssonResearch.Composition
