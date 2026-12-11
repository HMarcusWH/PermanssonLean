import PermanssonResearch.PartialObservation.AdvancedControl.Scope
import PermanssonResearch.PartialObservation.BeliefBellman
import Mathlib.Tactic.Linarith

/-!
# Actual finite-horizon control with countably many admissible actions

For a measurable Markov transition and bounded terminal payoff, the countable-menu
Bellman supremum is measurable.  The selected measurable policy is pointwise feasible
and has terminal return within `n * ε` of that supremum at horizon `n`.  The theorem
uses the actual controlled kernel and all-state feasibility.  It assumes neither
weak-Feller continuity nor a measurable posterior version beyond the kernel supplied
by the caller.  No exact maximizer or infinite-horizon optimum is asserted.
-/

namespace PermanssonResearch.PartialObservation.AdvancedControl

open MeasureTheory ProbabilityTheory
noncomputable section

variable {B : Type*} [MeasurableSpace B]

def value (T : Kernel (B × ℕ) B) (m : CountableMenu B) (terminal : B → ℝ) : ℕ → B → ℝ
  | 0 => terminal
  | n + 1 => m.supremum (stage T (value T m terminal n))

theorem measurable_value (T : Kernel (B × ℕ) B) (m : CountableMenu B)
    {terminal : B → ℝ} (ht : Measurable terminal) (n : ℕ) :
    Measurable (value T m terminal n) := by
  induction n with
  | zero => exact ht
  | succ n ih => exact m.measurable_supremum _ (measurable_stage T ih)

theorem value_bounded (T : Kernel (B × ℕ) B) [IsMarkovKernel T] (m : CountableMenu B)
    (terminal : B → ℝ) (D : ℝ) (ht : ∀ b, ‖terminal b‖ ≤ D) (n : ℕ) :
    ∀ b, ‖value T m terminal n b‖ ≤ D := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    apply m.supremum_bounded _ D
    intro a b
    simpa [stage] using norm_integral_le_of_norm_le_const (μ := T (b, a))
      (Filter.Eventually.of_forall ih)

def selectedAction (T : Kernel (B × ℕ) B) (m : CountableMenu B) (terminal : B → ℝ)
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) : B → ℕ :=
  m.choose (stage T (value T m terminal n)) ε hε

theorem selectedAction_feasible (T : Kernel (B × ℕ) B) (m : CountableMenu B)
    (terminal : B → ℝ) (ε : ℝ) (hε : 0 < ε) (n : ℕ) (b : B) :
    m.feasible b (selectedAction T m terminal ε hε n b) :=
  (m.choose_spec _ ε hε b).1

theorem measurable_selectedAction (T : Kernel (B × ℕ) B) (m : CountableMenu B)
    {terminal : B → ℝ} (ht : Measurable terminal) (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    Measurable (selectedAction T m terminal ε hε n) :=
  m.measurable_choose _ (measurable_stage T (measurable_value T m ht n)) ε hε

def selectedKernel (T : Kernel (B × ℕ) B) (m : CountableMenu B)
    {terminal : B → ℝ} (ht : Measurable terminal) (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    Kernel B B :=
  T.comap (fun b => (b, selectedAction T m terminal ε hε n b))
    (measurable_id.prodMk (measurable_selectedAction T m ht ε hε n))

instance selectedKernel_markov (T : Kernel (B × ℕ) B) [IsMarkovKernel T]
    (m : CountableMenu B) {terminal : B → ℝ} (ht : Measurable terminal)
    (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    IsMarkovKernel (selectedKernel T m ht ε hε n) := by
  unfold selectedKernel
  infer_instance

/-- Dominance covers actual observable-history policies with an explicit belief
projection law.  Almost-everywhere hidden-state support is not pointwise feasibility. -/
theorem policyReturn_le_value (T : Kernel (B × ℕ) B) [IsMarkovKernel T]
    (m : CountableMenu B) (terminal : B → ℝ) (ht : Measurable terminal)
    (D : ℝ) (hD : ∀ b, ‖terminal b‖ ≤ D)
    {H : Type*} [MeasurableSpace H] (β : H → B) (hβ : Measurable β)
    (step : ℕ → Kernel H H) [∀ n, IsMarkovKernel (step n)]
    (choose : ℕ → H → ℕ) (legal : ∀ n h, m.feasible (β h) (choose n h))
    (law : ∀ n h, (step n h).map β = T (β h, choose n h)) (n : ℕ) :
    ∀ h, policyReturn step (terminal ∘ β) n h ≤ value T m terminal n (β h) := by
  induction n with
  | zero => intro h; exact le_rfl
  | succ n ih =>
    intro h
    let V := value T m terminal n
    have hm : Measurable V := measurable_value T m ht n
    have hb := value_bounded T m terminal D hD n
    calc
      _ ≤ ∫ h', V (β h') ∂step n h := by
        apply integral_mono _ _ ih
        · exact (integrable_const D).mono'
            (measurable_return step (ht.comp hβ) n).aestronglyMeasurable
            (Filter.Eventually.of_forall (return_bounded step (fun h => hD (β h)) n))
        · exact (integrable_const D).mono' (hm.comp hβ).aestronglyMeasurable
            (Filter.Eventually.of_forall (fun h => hb (β h)))
      _ = stage T V (choose n h) (β h) := by
        unfold stage
        rw [← law n h, integral_map hβ.aemeasurable hm.aestronglyMeasurable]
      _ ≤ _ := m.action_le_supremum _ D
        (fun a b => by simpa [stage] using
          norm_integral_le_of_norm_le_const (μ := T (b, a)) (Filter.Eventually.of_forall hb))
        (β h) (choose n h) (legal n h)

theorem selected_le_value (T : Kernel (B × ℕ) B) [IsMarkovKernel T]
    (m : CountableMenu B) (terminal : B → ℝ) (ht : Measurable terminal)
    (D : ℝ) (hD : ∀ b, ‖terminal b‖ ≤ D) (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∀ b, policyReturn (selectedKernel T m ht ε hε) terminal n b ≤
      value T m terminal n b := by
  apply policyReturn_le_value T m terminal ht D hD id measurable_id
    (selectedKernel T m ht ε hε) (selectedAction T m terminal ε hε)
  · intro j b
    exact selectedAction_feasible T m terminal ε hε j b
  · intro j b
    simp [selectedKernel]

/-- The measurable policy actually run by `selectedKernel` loses at most epsilon
at each remaining stage.  The proof integrates the preceding-stage return bound. -/
theorem selected_near_value (T : Kernel (B × ℕ) B) [IsMarkovKernel T]
    (m : CountableMenu B) (terminal : B → ℝ) (ht : Measurable terminal)
    (D : ℝ) (hD : ∀ b, ‖terminal b‖ ≤ D) (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∀ b, value T m terminal n b ≤
      policyReturn (selectedKernel T m ht ε hε) terminal n b + (n : ℝ) * ε := by
  let step := selectedKernel T m ht ε hε
  induction n with
  | zero => intro b; simp [value, policyReturn]
  | succ n ih =>
    intro b
    let V := value T m terminal n
    let R := policyReturn step terminal n
    let a := selectedAction T m terminal ε hε n b
    have hm : Measurable V := measurable_value T m ht n
    have hr : Measurable R := measurable_return step ht n
    have hv := value_bounded T m terminal D hD n
    have hret := return_bounded step hD n
    have hiV : Integrable V (T (b, a)) :=
      (integrable_const D).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hv)
    have hiR : Integrable R (T (b, a)) :=
      (integrable_const D).mono' hr.aestronglyMeasurable (Filter.Eventually.of_forall hret)
    have hint : (∫ b', V b' ∂T (b, a)) ≤ (∫ b', R b' ∂T (b, a)) + (n : ℝ) * ε := by
      calc
        _ ≤ ∫ b', R b' + (n : ℝ) * ε ∂T (b, a) :=
          integral_mono hiV (hiR.add (integrable_const _)) ih
        _ = _ := by rw [integral_add hiR (integrable_const _)]; simp
    have hnear := (m.choose_spec (stage T V) ε hε b).2
    change value T m terminal (n + 1) b - ε < stage T V a b at hnear
    change value T m terminal (n + 1) b ≤
      (∫ b', R b' ∂T (b, a)) + ((n + 1 : ℕ) : ℝ) * ε
    unfold stage at hnear
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

end
end PermanssonResearch.PartialObservation.AdvancedControl
