import PermanssonResearch.PartialObservation.ConditionalBelief
import Mathlib.Probability.Kernel.MeasurableIntegral
import PermanssonResearch.ReverseSolver.BeliefHistory

/-! Finite common actions on a measurable belief state. Scores and terminal rewards may be
negative. The displayed action ordering resolves ties measurably. -/
open MeasureTheory ProbabilityTheory
namespace PermanssonResearch.PartialObservation
noncomputable section

variable {B C : Type*} [MeasurableSpace B] [MeasurableSpace C]

/-- Seed plus ordered alternatives is a nonempty menu by construction. -/
def best (q : C → B → ℝ) (seed : C) : List C → B → ℝ × C
  | [], b => (q seed b, seed)
  | c :: tail, b =>
    let incumbent := best q seed tail b
    if incumbent.1 ≤ q c b then (q c b, c) else incumbent

theorem measurable_best (q : C → B → ℝ) (hq : ∀ c, Measurable (q c)) (seed : C)
    (menu : List C) : Measurable (best q seed menu) := by
  induction menu with
  | nil => exact (hq seed).prodMk measurable_const
  | cons c tail ih =>
    exact Measurable.ite (measurableSet_le ih.fst (hq c)) ((hq c).prodMk measurable_const) ih

omit [MeasurableSpace B] [MeasurableSpace C] in
theorem best_attains (q : C → B → ℝ) (seed : C) (menu : List C) (b : B) :
    (best q seed menu b).1 = q (best q seed menu b).2 b := by
  induction menu with
  | nil => rfl
  | cons c tail ih => simp only [best]; split <;> simp_all

omit [MeasurableSpace B] [MeasurableSpace C] in
theorem best_upper (q : C → B → ℝ) (seed : C) (menu : List C) (b : B) (a : C)
    (ha : a = seed ∨ a ∈ menu) : q a b ≤ (best q seed menu b).1 := by
  induction menu with
  | nil =>
    have heq : a = seed := by simpa using ha
    subst a
    exact le_rfl
  | cons c tail ih =>
    simp only [List.mem_cons] at ha
    by_cases hac : a = c
    · subst a
      simp only [best]
      split <;> rename_i hh
      · exact le_rfl
      · exact le_of_not_ge hh
    · have htail : a = seed ∨ a ∈ tail := by tauto
      simp only [best]
      split <;> rename_i hh
      · exact (ih htail).trans hh
      · exact ih htail

/-- B may be the full measurable law space and T may be the actual integrated posterior transition. -/
def stage (T : Kernel (B × C) B) (v : B → ℝ) (c : C) (b : B) :=
  ∫ b', v b' ∂T (b,c)

theorem measurable_stage (T : Kernel (B × C) B) {v : B → ℝ} (hv : Measurable v) (c : C) :
    Measurable (stage T v c) :=
  hv.stronglyMeasurable.integral_kernel.measurable.comp (measurable_id.prodMk measurable_const)

def value (T : Kernel (B × C) B) (terminal : B → ℝ) (seed : C) (menu : List C) : ℕ → B → ℝ
  | 0 => terminal
  | n+1 => fun b => (best (stage T (value T terminal seed menu n)) seed menu b).1

theorem measurable_value (T : Kernel (B × C) B) {terminal : B → ℝ} (h : Measurable terminal)
    (seed : C) (menu : List C) (n : ℕ) : Measurable (value T terminal seed menu n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (measurable_best _ (measurable_stage T ih) _ _).fst

theorem value_bounded (T : Kernel (B × C) B) [IsMarkovKernel T] (terminal : B → ℝ)
    (seed : C) (menu : List C) (D : ℝ) (h : ∀ b, ‖terminal b‖ ≤ D) (n : ℕ) :
    ∀ b, ‖value T terminal seed menu n b‖ ≤ D := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro b
    change ‖(best _ _ _ _).1‖ ≤ D
    rw [best_attains]
    have bound (c : C) : ‖stage T (value T terminal seed menu n) c b‖ ≤ D := by
      simpa [stage] using norm_integral_le_of_norm_le_const (μ := T (b,c)) (Filter.Eventually.of_forall ih)
    exact bound _

def greedy (T : Kernel (B × C) B) (terminal : B → ℝ) (seed : C) (menu : List C) (n : ℕ) (b : B) :=
  (best (stage T (value T terminal seed menu n)) seed menu b).2

theorem measurable_greedy (T : Kernel (B × C) B) {terminal : B → ℝ} (h : Measurable terminal)
    (seed : C) (menu : List C) (n : ℕ) : Measurable (greedy T terminal seed menu n) :=
  (measurable_best _ (measurable_stage T (measurable_value T h seed menu n)) _ _).snd

variable {H : Type*} [MeasurableSpace H]

/-- Terminal payoff under the actual history transition with n stages remaining. -/
def policyReturn (step : ℕ → Kernel H H) (payoff : H → ℝ) : ℕ → H → ℝ
  | 0 => payoff
  | n+1 => fun h => ∫ h', policyReturn step payoff n h' ∂step n h

theorem measurable_return (step : ℕ → Kernel H H) {payoff : H → ℝ} (hp : Measurable payoff)
    (n : ℕ) : Measurable (policyReturn step payoff n) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact ih.stronglyMeasurable.integral_kernel.measurable

theorem return_bounded (step : ℕ → Kernel H H) [∀ n, IsMarkovKernel (step n)]
    {payoff : H → ℝ} {D : ℝ} (hp : ∀ h, ‖payoff h‖ ≤ D) (n : ℕ) :
    ∀ h, ‖policyReturn step payoff n h‖ ≤ D := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    intro h
    change ‖∫ h', policyReturn step payoff n h' ∂step n h‖ ≤ D
    simpa using norm_integral_le_of_norm_le_const (μ := step n h) (Filter.Eventually.of_forall ih)

/-- Any history-policy transition whose belief projection has the declared controlled law
is dominated. The premise is a measure identity at the actual history and chosen control. -/
theorem policyReturn_le_value (T : Kernel (B × C) B) [IsMarkovKernel T] (terminal : B → ℝ)
    (ht : Measurable terminal) (seed : C) (menu : List C) (D : ℝ) (hD : ∀ b, ‖terminal b‖ ≤ D)
    (β : H → B) (hβ : Measurable β) (step : ℕ → Kernel H H) [∀ n, IsMarkovKernel (step n)]
    (choose : ℕ → H → C) (legal : ∀ n h, choose n h = seed ∨ choose n h ∈ menu)
    (law : ∀ n h, (step n h).map β = T (β h,choose n h)) (n : ℕ) :
    ∀ h, policyReturn step (terminal ∘ β) n h ≤ value T terminal seed menu n (β h) := by
  induction n with
  | zero => intro h; exact le_rfl
  | succ n ih =>
    intro h
    let V := value T terminal seed menu n
    have hm : Measurable V := measurable_value T ht seed menu n
    have hb := value_bounded T terminal seed menu D hD n
    calc
      _ ≤ ∫ h', V (β h') ∂step n h := by
        apply integral_mono _ _ ih
        · exact (integrable_const D).mono' (measurable_return step (ht.comp hβ) n).aestronglyMeasurable
            (Filter.Eventually.of_forall (return_bounded step (fun h => hD (β h)) n))
        · exact (integrable_const D).mono' (hm.comp hβ).aestronglyMeasurable
            (Filter.Eventually.of_forall (fun h => hb (β h)))
      _ = stage T V (choose n h) (β h) := by
        unfold stage
        rw [← law n h, integral_map hβ.aemeasurable hm.aestronglyMeasurable]
      _ ≤ _ := best_upper _ _ _ _ _ (legal n h)

/-- The selected policy propagates the actual controlled belief transition and attains V. -/
def selectedKernel (T : Kernel (B × C) B) {terminal : B → ℝ} (ht : Measurable terminal)
    (seed : C) (menu : List C) (n : ℕ) : Kernel B B :=
  T.comap (fun b => (b,greedy T terminal seed menu n b))
    (measurable_id.prodMk (measurable_greedy T ht seed menu n))

theorem selected_attains (T : Kernel (B × C) B) {terminal : B → ℝ} (ht : Measurable terminal)
    (seed : C) (menu : List C) (n : ℕ) :
    policyReturn (selectedKernel T ht seed menu) terminal n = value T terminal seed menu n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext b
    change (∫ b', policyReturn _ _ n b' ∂T (b,greedy T terminal seed menu n b)) = _
    rw [ih]
    exact (best_attains (stage T (value T terminal seed menu n)) seed menu b).symm

end
end PermanssonResearch.PartialObservation
