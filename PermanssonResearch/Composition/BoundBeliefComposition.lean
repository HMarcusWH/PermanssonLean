import PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
import PermanssonResearch.Composition.CapabilityContract
import Mathlib.Tactic

/-! R5b: compose an actual rational observation-tree provider with its
chronological law. The declared terminal-state reward is NOT a residence
event, and the observe-initial-first convention is NOT the unshifted
research chronology. AdmittedExactly is a separate proved premise. -/
namespace PermanssonResearch.Composition

open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt
open PermanssonResearch.ReverseSolver
open MeasureTheory

set_option autoImplicit false

structure BoundBeliefSubject (ns nx na no : ℕ) where
  obs : RationalObservationInput ns nx na no
  prior : RationalBelief ns nx
  options : Fin (ns * nx) → Finset (Fin na)
  reward : Joint ns nx → ℚ
  horizon : ℕ

variable {ns nx na no : ℕ}

structure BoundBeliefReceipt (s : BoundBeliefSubject ns nx na no) where
  roots : Fin no → Belief.Tree (Fin na) (Fin no) s.horizon
  optimum : ℚ
  law : Joint ns nx → ℚ
  blindSeq : List (Fin na)
  blind : ℚ
  gain : ℚ

def checkBoundBelief (s : BoundBeliefSubject ns nx na no) (r : BoundBeliefReceipt s) : Bool :=
  checkBeliefTree s.obs s.options s.reward s.prior.weight s.horizon r.roots r.optimum r.law &&
    (checkBlind s.obs s.options s.reward s.prior.weight s.horizon r.blindSeq r.blind &&
      decide (r.gain = r.optimum - r.blind))

theorem checkBoundBelief_sound (s : BoundBeliefSubject ns nx na no)
    (r : BoundBeliefReceipt s) (h : checkBoundBelief s r = true) :
    checkBeliefTree s.obs s.options s.reward s.prior.weight s.horizon r.roots r.optimum r.law = true ∧
    checkBlind s.obs s.options s.reward s.prior.weight s.horizon r.blindSeq r.blind = true ∧
    r.gain = r.optimum - r.blind := by
  simpa only [checkBoundBelief, Bool.and_eq_true, decide_eq_true_eq] using h

/-- The extra research step at time zero observes the initial distribution:
no genuine action-dependent physical transition precedes this observation. -/
theorem bound_belief_initial_observation (s : BoundBeliefSubject ns nx na no)
    (g : Joint ns nx → ℚ) (c : Fin na) (o : Fin no) :
    (fun z' => ((model s.obs s.prior).observation 0 z' c).weight o *
      ∑ z, (g z : ℝ) * ((model s.obs s.prior).transition 0 z c).weight z') =
      fun z' => ((observe s.obs g o z' : ℚ) : ℝ) :=
  num_zero s.obs s.prior g c o

/-- Every later research step uses the actual controlled P/U atom, followed
by observation of its successor. The time-zero identity is not reused. -/
theorem bound_belief_later_observation (s : BoundBeliefSubject ns nx na no)
    (g : Joint ns nx → ℚ) (t : ℕ) (c : Fin na) (o : Fin no) :
    (fun z' => ((model s.obs s.prior).observation (t+1) z' c).weight o *
      ∑ z, (g z : ℝ) * ((model s.obs s.prior).transition (t+1) z c).weight z') =
      fun z' => ((observe s.obs (advance s.obs g c) o z' : ℚ) : ℝ) :=
  num_succ s.obs s.prior g t c o

variable [NeZero na]

/-- Every admitted behavioral observation-history policy obeys the checked
bound, and the selected policy attains it on the SAME chronological law. -/
theorem checked_bound_belief_optimum (s : BoundBeliefSubject ns nx na no)
    (r : BoundBeliefReceipt s) (h : checkBoundBelief s r = true) :
    (∀ π : Belief.Behavioral (Fin na) (Fin no) (s.horizon + 1),
      RootLegal s.obs s.prior s.options s.horizon π →
        actualValue s.obs s.prior s.reward s.horizon π ≤ (r.optimum : ℝ)) ∧
    RootLegal s.obs s.prior s.options s.horizon (selectedPolicy s.horizon r.roots) ∧
    actualValue s.obs s.prior s.reward s.horizon (selectedPolicy s.horizon r.roots) =
      (r.optimum : ℝ) :=
  checked_observation_optimum s.obs s.prior s.options s.reward s.horizon
    r.roots r.optimum r.law (checkBoundBelief_sound s r h).1

theorem checked_bound_belief_terminal (s : BoundBeliefSubject ns nx na no)
    (r : BoundBeliefReceipt s) (h : checkBoundBelief s r = true) (z : Joint ns nx) :
    (∫ q, (if Belief.Model.terminal (s.horizon + 1) q.1 q.2 = z then (1 : ℝ) else 0)
      ∂((model s.obs s.prior).chronologicalLaw (s.horizon + 1) 0 (realPrior s.prior)
        (selectedPolicy s.horizon r.roots)).pmf.toMeasure) = (r.law z : ℝ) :=
  checked_terminal_law s.obs s.prior s.options s.reward s.horizon
    r.roots r.optimum r.law (checkBoundBelief_sound s r h).1 z

theorem checked_bound_belief_blind (s : BoundBeliefSubject ns nx na no)
    (r : BoundBeliefReceipt s) (h : checkBoundBelief s r = true) :
    RootLegal s.obs s.prior s.options s.horizon (blindPolicy s.horizon r.blindSeq) ∧
    actualValue s.obs s.prior s.reward s.horizon (blindPolicy s.horizon r.blindSeq) =
      (r.blind : ℝ) ∧
    ∀ seq : List (Fin na), seq.length = s.horizon →
      seqLegal s.obs s.options seq s.prior.weight = true →
      actualValue s.obs s.prior s.reward s.horizon (blindPolicy s.horizon seq) ≤
        (r.blind : ℝ) :=
  checked_blind s.obs s.prior s.options s.reward s.horizon r.blindSeq r.blind
    (checkBoundBelief_sound s r h).2.1

theorem checked_bound_belief_gain (s : BoundBeliefSubject ns nx na no)
    (r : BoundBeliefReceipt s) (h : checkBoundBelief s r = true) :
    r.gain = r.optimum - r.blind ∧ 0 ≤ r.gain := by
  obtain ⟨ht, hb, hg⟩ := checkBoundBelief_sound s r h
  have hle := checked_value_of_observation s.obs s.prior s.options s.reward s.horizon
    r.roots r.optimum r.law r.blindSeq r.blind ht hb
  refine ⟨hg, ?_⟩
  rw [hg]
  exact sub_nonneg.mpr hle

/-- The composition guarantee carries the actual source menu, optimum,
selected terminal law, blind policy guarantee and gain as one typed object.
The two chronology correspondences above are checked independently. -/
structure BoundBeliefGuarantee (s : BoundBeliefSubject ns nx na no)
    (r : BoundBeliefReceipt s) : Prop where
  menu_exact : AdmittedExactly s.obs.worldInput s.options
  optimum :
    (∀ π : Belief.Behavioral (Fin na) (Fin no) (s.horizon + 1),
      RootLegal s.obs s.prior s.options s.horizon π →
        actualValue s.obs s.prior s.reward s.horizon π ≤ (r.optimum : ℝ)) ∧
    RootLegal s.obs s.prior s.options s.horizon (selectedPolicy s.horizon r.roots) ∧
    actualValue s.obs s.prior s.reward s.horizon (selectedPolicy s.horizon r.roots) =
      (r.optimum : ℝ)
  terminal :
    ∀ z : Joint ns nx,
      (∫ q, (if Belief.Model.terminal (s.horizon + 1) q.1 q.2 = z then (1 : ℝ) else 0)
        ∂((model s.obs s.prior).chronologicalLaw (s.horizon + 1) 0 (realPrior s.prior)
          (selectedPolicy s.horizon r.roots)).pmf.toMeasure) = (r.law z : ℝ)
  blind :
    RootLegal s.obs s.prior s.options s.horizon (blindPolicy s.horizon r.blindSeq) ∧
    actualValue s.obs s.prior s.reward s.horizon (blindPolicy s.horizon r.blindSeq) =
      (r.blind : ℝ) ∧
    ∀ seq : List (Fin na), seq.length = s.horizon →
      seqLegal s.obs s.options seq s.prior.weight = true →
      actualValue s.obs s.prior s.reward s.horizon (blindPolicy s.horizon seq) ≤ (r.blind : ℝ)
  gain : r.gain = r.optimum - r.blind ∧ 0 ≤ r.gain

theorem checked_bound_belief (s : BoundBeliefSubject ns nx na no)
    (r : BoundBeliefReceipt s) (hexact : AdmittedExactly s.obs.worldInput s.options)
    (h : checkBoundBelief s r = true) : BoundBeliefGuarantee s r :=
  ⟨hexact, checked_bound_belief_optimum s r h, checked_bound_belief_terminal s r h,
    checked_bound_belief_blind s r h, checked_bound_belief_gain s r h⟩

end PermanssonResearch.Composition
