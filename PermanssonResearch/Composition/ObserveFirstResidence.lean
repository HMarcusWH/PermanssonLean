import PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
import PermanssonResearch.Composition.BeliefResidenceComposition

/-! Hidden residence on the application's finite observe-first law. Lifting adds
one deterministic private coordinate to each state. The observation and action
alphabets, policy and probability of every physical sample are preserved. -/

namespace PermanssonResearch.Composition.ObserveFirstResidence

open PermanssonResearch.ReverseSolver
open PermanssonResearch.ApplicationBridge
open Belief FiniteMonitor MeasureTheory
open scoped Classical

set_option autoImplicit false

noncomputable section

variable {Z C O S : Type*} [Fintype Z] [Fintype C] [Fintype O] [Fintype S]

/-- Add the deterministic hidden coordinate to each atom of a stochastic row. -/
def graphRow (b : Distribution Z) (coordinate : Z → S) : Distribution (Z × S) where
  weight q := if q.2 = coordinate q.1 then b.weight q.1 else 0
  nonneg q := by split_ifs <;> first | exact b.nonneg _ | exact le_rfl
  sum_one := by rw [Fintype.sum_prod_type]; simpa using b.sum_one

variable (M : Model Z C O) (step : ℕ → Z → S → C → Z → S) (initial : Z → S)

def liftModel : Model (Z × S) C O where
  transition t q c := graphRow (M.transition t q.1 c) (step t q.1 q.2 c)
  observation t q c := M.observation t q.1 c
  default := graphRow M.default initial

theorem physical_transition_marginal (t : ℕ) (q : Z × S) (c : C) (z : Z) :
    (∑ s, ((liftModel M step initial).transition t q c).weight (z,s)) =
      (M.transition t q.1 c).weight z := by
  simp [liftModel, graphRow]

theorem hidden_observation_row (t : ℕ) (z : Z) (s : S) (c : C) :
    (liftModel M step initial).observation t (z,s) c = M.observation t z c := rfl

/-- Canonical lift of a literal chronological sample, including null histories. -/
def decorate : (n : ℕ) → ℕ → Z → S → Samples Z C O n → Samples (Z × S) C O n
  | 0, _, _, _, _ => PUnit.unit
  | n+1, t, y, s, p =>
    let z := p.2.2.1
    let next := step t y s p.1 z
    (p.1, p.2.1, (z, next), decorate n (t+1) z next p.2.2.2)

omit [Fintype Z] [Fintype C] [Fintype O] [Fintype S] in
theorem decorate_preserves_observations (n : ℕ) :
    ∀ t y s (p : Samples Z C O n),
      Samples.observable n (decorate step n t y s p) = Samples.observable n p := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intros; simp only [decorate, Samples.observable, ih]

private def sampleMean (h t : ℕ) (π : Behavioral C O h) (y : Z)
    (f : Samples Z C O h → ℝ) : ℝ := ∑ p, M.sampleMass h t π y p * f p

private theorem sampleMean_succ (h t : ℕ) (π : Behavioral C O (h+1)) (y : Z)
    (f : Samples Z C O (h+1) → ℝ) :
    sampleMean M (h+1) t π y f =
      ∑ c, ∑ o, ∑ z, π.1.weight c * (M.transition t y c).weight z *
        (M.observation t z c).weight o *
        sampleMean M h (t+1) (π.2 c o) z (fun p => f (c,o,z,p)) := by
  change (∑ p : C × (O × (Z × Samples Z C O h)), _ * f p) = _
  simp only [Fintype.sum_prod_type, Model.sampleMass, sampleMean, Finset.mul_sum, mul_assoc]

/-- Any payoff of the augmented sample has the same expectation as the same
payoff on the canonical decoration of the original policy's physical sample. -/
private theorem lift_sampleMean (h : ℕ) :
    ∀ (t : ℕ) (π : Behavioral C O h) (y : Z) (s : S)
      (f : Samples (Z × S) C O h → ℝ),
      sampleMean (liftModel M step initial) h t π (y,s) f =
        sampleMean M h t π y (fun p => f (decorate step h t y s p)) := by
  induction h with
  | zero =>
    intro t π y s f
    change (∑ p : PUnit, (1 : ℝ) * f p) = ∑ _p : PUnit, (1 : ℝ) * f PUnit.unit
    simp only [Fintype.sum_unique, one_mul]
    apply Finset.sum_eq_single PUnit.unit
    · intro p _ hp
      exact (hp (by cases p; rfl)).elim
    · intro hp
      exact (hp (Finset.mem_univ _)).elim
  | succ h ih =>
    intro t π y s f
    rw [sampleMean_succ, sampleMean_succ]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro o _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    simp only [liftModel, graphRow, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact congrArg (fun v : ℝ => π.1.weight c * (M.transition t y c).weight z *
      (M.observation t z c).weight o * v)
      (ih (t+1) (π.2 c o) z (step t y s c z) (fun p => f (c,o,(z,step t y s c z),p)))

/-- Exact change of variables for the two actual finite chronological laws.
Taking a physical-path indicator gives equality of the corresponding masses. -/
theorem lift_chronological_integral [Nonempty C] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (b : Distribution Z) (h t : ℕ) (π : Behavioral C O h)
    (f : (Z × S) × Samples (Z × S) C O h → ℝ) :
    (∫ q, f q ∂((liftModel M step initial).chronologicalLaw h t (graphRow b initial) π).pmf.toMeasure) =
    (∫ p, f ((p.1, initial p.1), decorate step h t p.1 (initial p.1) p.2)
      ∂(M.chronologicalLaw h t b π).pmf.toMeasure) := by
  rw [Distribution.integral_eq_dot, Distribution.integral_eq_dot]
  simp only [Distribution.dot, Fintype.sum_prod_type, Model.chronologicalLaw, mul_assoc]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [← Finset.mul_sum]
  simp only [graphRow, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact congrArg (fun v => b.weight y * v) (lift_sampleMean M step initial h t π y
    (initial y) (fun p => f ((y, initial y), p)))

variable {ns nx na no : ℕ}

/-- Research step zero is an identity transition that only obtains a readout.
Later Research step t+1 consumes physical transition t. -/
def physicalStep (η : Monitor (Fin na) (ns*nx) S) :
    ℕ → BeliefTreeReceipt.Joint ns nx → S → Fin na → BeliefTreeReceipt.Joint ns nx → S
  | 0, _, s, _, _ => s
  | t+1, y, s, a, z => η.update t s (ControlTableReceipt.jointIndex y) a
      (ControlTableReceipt.jointIndex z)

def physicalWord : (h : ℕ) → Samples (BeliefTreeReceipt.Joint ns nx) (Fin na) (Fin no) h →
    List (Fin na × Fin (ns*nx))
  | 0, _ => []
  | h+1, p => (p.1, ControlTableReceipt.jointIndex p.2.2.1) :: physicalWord h p.2.2.2

theorem physicalWord_length (h : ℕ) :
    ∀ p : Samples (BeliefTreeReceipt.Joint ns nx) (Fin na) (Fin no) h,
      (physicalWord h p).length = h := by
  induction h with
  | zero => intros; rfl
  | succ h ih => intros; simp only [physicalWord, List.length_cons, ih]

/-- A successful hidden retryable run over T+d physical transitions consists
of d+1 consecutive target states, with its first state at an index at most T. -/
theorem retryable_physical_deadline (G : Fin (ns*nx) → Prop) [DecidablePred G]
    (T d : ℕ) (y : BeliefTreeReceipt.Joint ns nx)
    (p : Samples (BeliefTreeReceipt.Joint ns nx) (Fin na) (Fin no) (T+d)) :
    let z := ControlTableReceipt.jointIndex y
    let xs := physicalWord (T+d) p
    retryEvent G d z xs = true ↔
      ∃ pre block post, z :: xs.map Prod.snd = pre ++ block ++ post ∧
        pre.length ≤ T ∧ block.length = d+1 ∧ ∀ w ∈ block, G w :=
  retry_event_deadline G T d _ _ (physicalWord_length (T+d) p)

omit [Fintype S] in
private theorem terminal_after_real_steps (η : Monitor (Fin na) (ns*nx) S) (h : ℕ) :
    ∀ (t : ℕ) (y : BeliefTreeReceipt.Joint ns nx) (s : S)
      (p : Samples (BeliefTreeReceipt.Joint ns nx) (Fin na) (Fin no) h),
      let last := Model.terminal h (y,s) (decorate (physicalStep η) h (t+1) y s p)
      (ControlTableReceipt.jointIndex last.1, last.2) =
        FiniteMonitor.run η t (ControlTableReceipt.jointIndex y) s (physicalWord h p) := by
  induction h with
  | zero => intros; rfl
  | succ h ih => intro t y s p; exact ih (t+1) _ _ _

variable [NeZero na] (m : RationalObservationInput ns nx na no) (prior : RationalBelief ns nx)

omit [NeZero na] in
/-- The dummy transition has the same physical start and successor on every
positive-mass atom, including at horizon zero. -/
theorem root_identity_on_support (h : ℕ) (π : Behavioral (Fin na) (Fin no) (h+1))
    (y : BeliefTreeReceipt.Joint ns nx) (p : Samples _ (Fin na) (Fin no) (h+1))
    (hp : (BeliefTreeReceipt.model m prior).sampleMass (h+1) 0 π y p ≠ 0) :
    p.2.2.1 = y := by
  by_contra hn
  apply hp
  simp [Model.sampleMass, BeliefTreeReceipt.model, Distribution.pure, hn]

/-- Terminal reward of a private monitor under the augmented observe-first model. -/
def hiddenReward [MeasurableSpace S] [MeasurableSingletonClass S]
    (η : Monitor (Fin na) (ns*nx) S) (h : ℕ) (π : Behavioral (Fin na) (Fin no) (h+1)) : ℝ :=
  let init := fun y => η.initial (ControlTableReceipt.jointIndex y)
  let aug := liftModel (BeliefTreeReceipt.model m prior) (physicalStep η) init
  ∫ q, (let last := Model.terminal (h+1) q.1 q.2
        (η.reward (ControlTableReceipt.jointIndex last.1) last.2 : ℝ))
    ∂(aug.chronologicalLaw (h+1) 0 (graphRow (BeliefTreeReceipt.realPrior prior) init) π).pmf.toMeasure

/-- Physical event probability under the original application law. -/
def physicalProbability (event : Fin (ns*nx) → List (Fin na × Fin (ns*nx)) → Bool)
    (h : ℕ) (π : Behavioral (Fin na) (Fin no) (h+1)) : ℝ :=
  ∫ p, (if event (ControlTableReceipt.jointIndex p.1) (physicalWord h p.2.2.2.2)
        then (1 : ℝ) else 0)
    ∂((BeliefTreeReceipt.model m prior).chronologicalLaw (h+1) 0
      (BeliefTreeReceipt.realPrior prior) π).pmf.toMeasure

/-- Equality to the independently specified physical event for the same policy.
The controller receives only its own actions and readouts. -/
theorem hidden_event_probability [MeasurableSpace S] [MeasurableSingletonClass S]
    (η : Monitor (Fin na) (ns*nx) S)
    (event : Fin (ns*nx) → List (Fin na × Fin (ns*nx)) → Bool)
    (bind : TraceEventBinding η event) (h : ℕ) (π : Behavioral (Fin na) (Fin no) (h+1)) :
    hiddenReward m prior η h π = physicalProbability m prior event h π := by
  unfold hiddenReward physicalProbability
  dsimp only
  rw [lift_chronological_integral]
  rw [Distribution.integral_eq_dot, Distribution.integral_eq_dot]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : (BeliefTreeReceipt.model m prior).sampleMass (h+1) 0 π p.1 p.2 = 0
  · simp [Model.chronologicalLaw, hp]
  · have hy := root_identity_on_support m prior h π p.1 p.2 hp
    let z := ControlTableReceipt.jointIndex p.1
    have ht := terminal_after_real_steps η h 0 p.2.2.2.1 (η.initial z) p.2.2.2.2
    have hs : ControlTableReceipt.jointIndex p.2.2.2.1 = z := congrArg _ hy
    rw [hs] at ht
    apply congrArg (fun v : ℝ => _ * v)
    exact (congrArg (monitoredReward η) ht).trans (bind z _)

/-- For the same policy and horizon, the failed first attempt can only lower
the event probability. A retry may complete a later target block. -/
theorem first_entry_le_retryable (G : Fin (ns*nx) → Prop) [DecidablePred G] (T d : ℕ)
    (π : Behavioral (Fin na) (Fin no) (T+d+1)) :
    physicalProbability m prior (firstEvent G T d) (T+d) π ≤
      physicalProbability m prior (retryEvent G d) (T+d) π := by
  unfold physicalProbability
  rw [Distribution.integral_eq_dot, Distribution.integral_eq_dot]
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (Distribution.nonneg _ p)
  let y := ControlTableReceipt.jointIndex p.1
  let xs := physicalWord (T+d) p.2.2.2.2
  change (if firstEvent G T d y xs then (1 : ℝ) else 0) ≤
    if retryEvent G d y xs then 1 else 0
  by_cases hf : firstEvent G T d y xs = true
  · obtain ⟨pre, block, post, hw, ht, _, hl, hall⟩ := (first_event_deadline G T d y xs).mp hf
    have hr := (retry_event_deadline G T d y xs (physicalWord_length _ _)).mpr
      ⟨pre, block, post, hw, ht, hl, hall⟩
    simp [hf, hr]
  · by_cases hr : retryEvent G d y xs = true <;> simp [hf, hr]

theorem retryable_probability (G : Fin (ns*nx) → Prop) [DecidablePred G] (T d : ℕ)
    (π : Behavioral (Fin na) (Fin no) (T+d+1)) :
    hiddenReward m prior (compactResidenceMonitor G d).toMonitor (T+d) π =
      physicalProbability m prior (retryEvent G d) (T+d) π :=
  hidden_event_probability m prior _ _ (retry_trace_binding G d) _ π

theorem first_entry_probability (G : Fin (ns*nx) → Prop) [DecidablePred G] (T d : ℕ)
    [MeasurableSpace (FirstState d)] [MeasurableSingletonClass (FirstState d)]
    (π : Behavioral (Fin na) (Fin no) (T+d+1)) :
    hiddenReward m prior (firstEntryMonitor G T d).toMonitor (T+d) π =
      physicalProbability m prior (firstEvent G T d) (T+d) π :=
  hidden_event_probability m prior _ _ (first_trace_binding G T d) _ π

end
end PermanssonResearch.Composition.ObserveFirstResidence
