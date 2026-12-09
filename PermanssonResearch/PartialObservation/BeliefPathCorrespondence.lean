import PermanssonResearch.PartialObservation.BeliefPolicyLaw

/-! Reconstruction of the unobserved endpoint and finite iteration of the filtering identity
on the independently generated physical hidden-state/observation chronology. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PermanssonResearch.PartialObservation
noncomputable section

variable {H C O Y : Type*} [MeasurableSpace H] [MeasurableSpace C] [MeasurableSpace O]
    [MeasurableSpace Y]
variable (K : Kernel (C × Y) Y) (sensor : Kernel (C × Y) O)
    [IsMarkovKernel K] [IsMarkovKernel sensor]

omit [IsMarkovKernel K] [IsMarkovKernel sensor] in
theorem joint_apply (b : Belief Y) (c : C) {s : Set (O × Y)} (hs : MeasurableSet s) :
    joint K sensor (b,c) s = ∫⁻ y, markedStep K sensor (c,y) s ∂b.val := by
  rw [joint, Kernel.comp_apply' _ _ _ hs,
    Kernel.lintegral_deterministic_prod _ _ _ ((markedStep K sensor).measurable_coe hs)]
  rfl

/-- Raw hidden/observed marked output of a physical transition at a chosen action. -/
def emitted (append : (H × C) × O → H) : Kernel ((H × Y) × C) (H × Y) :=
  let retain : Kernel ((H × Y) × C) (H × C) :=
    Kernel.deterministic (fun p => (p.1.1,p.2)) (measurable_fst.fst.prodMk measurable_snd)
  let move := (markedStep K sensor).comap (fun p : (H × Y) × C => (p.2,p.1.2))
    (measurable_snd.prodMk measurable_fst.snd)
  (retain.prod move).map (fun p => (append (p.1,p.2.1),p.2.2))

omit [IsMarkovKernel K] [IsMarkovKernel sensor] in
theorem chronological_eq (append : (H × C) × O → H) (π : Kernel H C) :
    chronologicalStep π K sensor append =
      emitted K sensor append ∘ₖ (Kernel.id.prod (π.prodMkRight Y)) := by
  unfold chronologicalStep emitted
  rw [Kernel.map_comp]

theorem emitted_apply (append : (H × C) × O → H) (ha : Measurable append)
    (x : H) (y : Y) (c : C) {s : Set (H × Y)} (hs : MeasurableSet s) :
    emitted K sensor append ((x,y),c) s =
      markedStep K sensor (c,y) ((fun p : O × Y => (append ((x,c),p.1),p.2)) ⁻¹' s) := by
  have hm : Measurable (fun p : (H × C) × (O × Y) => (append (p.1,p.2.1),p.2.2)) :=
    (ha.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  rw [emitted, Kernel.map_apply' _ hm _ hs, Kernel.deterministic_prod_apply' _ _ _ (hm hs)]
  rfl

def reconstruct : Kernel (Record H Y) (Record H Y × Y) := Kernel.id.prod (prior.prodMkLeft H)

instance : IsMarkovKernel (reconstruct (H := H) (Y := Y)) := by unfold reconstruct; infer_instance

variable [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace.CountableOrCountablyGenerated (Belief Y × C) O]
    (R : Kernel (Belief Y × C) (O × Y)) [IsMarkovKernel R]
    (append : (H × C) × O → H)

theorem action_hidden (ha : Measurable append) (q : Record H Y × C)
    {s : Set (Record H Y × Y)} (hs : MeasurableSet s) :
    R (input q) ((fun p : O × Y => (advance R append (q,p.1),p.2)) ⁻¹' s) =
      (reconstruct ∘ₖ actionRecord R append) q s := by
  have hstep : Measurable (fun o => advance R append (q,o)) :=
    (measurable_advance R append ha).comp measurable_prodMk_left
  have hm : Measurable (fun p : O × Y => (advance R append (q,p.1),p.2)) :=
    (hstep.comp measurable_fst).prodMk measurable_snd
  have hd := congrArg (fun Q : Kernel (Belief Y × C) (O × Y) =>
    Q (input q) ((fun p : O × Y => (advance R append (q,p.1),p.2)) ⁻¹' s)) (disintegrate R)
  rw [Kernel.compProd_apply (hm hs)] at hd
  have hrec : Measurable (fun p => reconstruct (advance R append p) s) :=
    (reconstruct.measurable_coe hs).comp (measurable_advance R append ha)
  rw [← hd, Kernel.comp_apply' _ _ _ hs, actionRecord,
    Kernel.lintegral_map _ (measurable_advance R append ha) _ (reconstruct.measurable_coe hs),
    Kernel.lintegral_id_prod hrec]
  apply lintegral_congr
  intro o
  rw [reconstruct, Kernel.id_prod_apply' _ _ hs]
  rfl

/-- Starting with the record's conditional hidden law, the physical chronological transition
and filtering followed by reconstruction are exactly the same joint kernel. -/
theorem chronology_intertwines (ha : Measurable append) (π : Kernel (Record H Y) C)
    [IsMarkovKernel π] :
    chronologicalStep π K sensor (advance (joint K sensor) append) ∘ₖ reconstruct =
      reconstruct ∘ₖ behavioralStep (joint K sensor) append π := by
  let R := joint K sensor
  let a := advance R append
  have hA : Measurable a := measurable_advance R append ha
  let E := emitted K sensor a
  ext x s hs
  have : IsProbabilityMeasure x.2.val := x.2.property
  conv_lhs =>
    rw [chronological_eq, Kernel.comp_apply' _ _ _ hs, reconstruct,
      Kernel.lintegral_id_prod ((E ∘ₖ (Kernel.id.prod (π.prodMkRight Y))).measurable_coe hs)]
  change (∫⁻ y, (E ∘ₖ (Kernel.id.prod (π.prodMkRight Y))) (x,y) s ∂x.2.val) = _
  have he (y : Y) : (E ∘ₖ (Kernel.id.prod (π.prodMkRight Y))) (x,y) s =
      ∫⁻ c, E ((x,y),c) s ∂π x := by
    rw [Kernel.comp_apply' _ _ _ hs, Kernel.lintegral_id_prod (E.measurable_coe hs)]
    rfl
  simp_rw [he]
  change (∫⁻ y, ∫⁻ c, E ((x,y),c) s ∂π x ∂x.2.val) = _
  have hx : Measurable (fun p : Y × C => E ((x,p.1),p.2) s) :=
    (E.measurable_coe hs).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hx.aemeasurable]
  rw [behavioralStep, ← Kernel.comp_assoc, Kernel.comp_apply' _ _ _ hs,
    Kernel.lintegral_id_prod ((reconstruct ∘ₖ actionRecord R append).measurable_coe hs)]
  apply lintegral_congr
  intro c
  have hm : Measurable (fun p : O × Y => (a ((x,c),p.1),p.2)) :=
    ((hA.comp measurable_prodMk_left).comp measurable_fst).prodMk measurable_snd
  change (∫⁻ y, emitted K sensor a ((x,y),c) s ∂x.2.val) = _
  simp_rw [emitted_apply K sensor a hA x _ c hs]
  rw [← joint_apply K sensor x.2 c (hm hs)]
  exact action_hidden R append ha (x,c) hs

/-- For every horizon, propagating the original hidden state gives the same joint law as
propagating only observable records and reconstructing the endpoint from the posterior.
Y may include a private event-monitor state before observations are generated. -/
theorem physical_path_eq (ha : Measurable append) (ν : Measure (Record H Y))
    (π : ℕ → Kernel (Record H Y) C) [∀ n, IsMarkovKernel (π n)] (n : ℕ) :
    actual (reconstruct ∘ₘ ν)
      (fun j => chronologicalStep (π j) K sensor (advance (joint K sensor) append)) n =
    reconstruct ∘ₘ actual ν (fun j => behavioralStep (joint K sensor) append (π j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [actual, ih, Measure.comp_assoc, chronology_intertwines K sensor append ha]

/-- n-stage terminal kernel with policy indexed by the number of remaining stages. -/
def terminalKernel {X : Type*} [MeasurableSpace X] (steps : ℕ → Kernel X X) : ℕ → Kernel X X
  | 0 => Kernel.id
  | n+1 => terminalKernel steps n ∘ₖ steps n

instance {X : Type*} [MeasurableSpace X] (steps : ℕ → Kernel X X)
    [∀ j, IsMarkovKernel (steps j)] (n : ℕ) : IsMarkovKernel (terminalKernel steps n) := by
  induction n with
  | zero => exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ n ih => unfold terminalKernel; infer_instance

theorem terminal_integral {X : Type*} [MeasurableSpace X] (steps : ℕ → Kernel X X)
    [∀ j, IsMarkovKernel (steps j)] (f : X → ℝ) (hf : Measurable f) (D : ℝ) (hD : ∀ x, ‖f x‖ ≤ D)
    (n : ℕ) (x : X) : (∫ y, f y ∂terminalKernel steps n x) = policyReturn steps f n x := by
  induction n generalizing x with
  | zero => exact integral_dirac' _ _ hf.stronglyMeasurable
  | succ n ih =>
    have hi : Integrable f (terminalKernel steps (n+1) x) :=
      (integrable_const D).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hD)
    rw [terminalKernel, Kernel.integral_comp hi]
    simp only [ih, policyReturn]

theorem terminal_intertwines (ha : Measurable append) (π : ℕ → Kernel (Record H Y) C)
    [∀ j, IsMarkovKernel (π j)] (n : ℕ) :
    terminalKernel (fun j => chronologicalStep (π j) K sensor (advance (joint K sensor) append)) n
      ∘ₖ reconstruct =
    reconstruct ∘ₖ terminalKernel (fun j => behavioralStep (joint K sensor) append (π j)) n := by
  induction n with
  | zero => simp [terminalKernel]
  | succ n ih =>
    simp only [terminalKernel, Kernel.comp_assoc, chronology_intertwines K sensor append ha]
    rw [← Kernel.comp_assoc, ih, Kernel.comp_assoc]

def hiddenPayoff (g : Y → ℝ) (b : Belief Y) := ∫ y, g y ∂b.val

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem measurable_hiddenPayoff (g : Y → ℝ) (hg : Measurable g) : Measurable (hiddenPayoff g) :=
  hg.stronglyMeasurable.integral_kernel (κ := prior) |>.measurable

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem bounded_hiddenPayoff (g : Y → ℝ) (D : ℝ) (hD : ∀ y, ‖g y‖ ≤ D) (b : Belief Y) :
    ‖hiddenPayoff g b‖ ≤ D := by
  have : IsProbabilityMeasure b.val := b.property
  simpa [hiddenPayoff] using norm_integral_le_of_norm_le_const (μ := b.val) (Filter.Eventually.of_forall hD)

/-- Exact equality of finite hidden chronological payoff and observable-record policy return. -/
theorem physical_payoff (ha : Measurable append) (π : ℕ → Kernel (Record H Y) C)
    [∀ j, IsMarkovKernel (π j)] (g : Y → ℝ) (hg : Measurable g) (D : ℝ) (hD : ∀ y, ‖g y‖ ≤ D)
    (n : ℕ) (x : Record H Y) :
    (∫ z, g z.2 ∂(terminalKernel (fun j => chronologicalStep (π j) K sensor
      (advance (joint K sensor) append)) n ∘ₖ reconstruct) x) =
    policyReturn (fun j => behavioralStep (joint K sensor) append (π j)) (hiddenPayoff g ∘ Prod.snd) n x := by
  let R := joint K sensor
  let steps := fun j => behavioralStep R append (π j)
  have : ∀ j, IsMarkovKernel (steps j) := fun j => behavioralStep_markov R append ha (π j)
  rw [terminal_intertwines K sensor append ha]
  have hi : Integrable (fun z : Record H Y × Y => g z.2) ((reconstruct ∘ₖ terminalKernel steps n) x) :=
    (integrable_const D).mono' (hg.comp measurable_snd).aestronglyMeasurable (Filter.Eventually.of_forall fun z => hD z.2)
  rw [Kernel.integral_comp hi]
  have hrec (q : Record H Y) : (∫ z, g z.2 ∂reconstruct q) = hiddenPayoff g q.2 := by
    have hm : reconstruct q = q.2.val.map (Prod.mk q) := by
      ext s hs
      rw [reconstruct, Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]
      rfl
    have hg' : Measurable (fun z : Record H Y × Y => g z.2) := hg.comp measurable_snd
    rw [hm, integral_map measurable_prodMk_left.aemeasurable hg'.aestronglyMeasurable]
    rfl
  simp_rw [hrec]
  exact terminal_integral steps (hiddenPayoff g ∘ Prod.snd) ((measurable_hiddenPayoff g hg).comp measurable_snd)
    D (fun q => bounded_hiddenPayoff g D hD q.2) n x

/-- Real randomized observable-history policies are bounded on the original physical terminal law. -/
theorem physical_optimal_bound (ha : Measurable append) (π : ℕ → Kernel (Record H Y) C)
    [∀ j, IsMarkovKernel (π j)] (g : Y → ℝ) (hg : Measurable g) (D : ℝ) (hD : ∀ y, ‖g y‖ ≤ D)
    (seed : C) (menu : List C) (full : ∀ c, c = seed ∨ c ∈ menu) (n : ℕ) (x : Record H Y) :
    (∫ z, g z.2 ∂(terminalKernel (fun j => chronologicalStep (π j) K sensor
      (advance (joint K sensor) append)) n ∘ₖ reconstruct) x) ≤
    value (beliefTransition (joint K sensor)) (hiddenPayoff g) seed menu n x.2 := by
  rw [physical_payoff K sensor append ha π g hg D hD]
  exact behavioral_upper _ _ ha π _ (measurable_hiddenPayoff g hg) D (bounded_hiddenPayoff g D hD)
    seed menu full n x

instance (u : Belief Y → ℝ) (hu : Measurable u) (seed : C) (menu : List C) (n : ℕ) :
    IsMarkovKernel (selectedControl (H := H) R u hu seed menu n) := by
  unfold selectedControl
  infer_instance

/-- Attainment by the very same selected control when run on the original hidden chronology. -/
theorem physical_attained (ha : Measurable append) (g : Y → ℝ) (hg : Measurable g) (D : ℝ)
    (hD : ∀ y, ‖g y‖ ≤ D) (seed : C) (menu : List C) (n : ℕ) (x : Record H Y) :
    let π := selectedControl (H := H) (joint K sensor) (hiddenPayoff g) (measurable_hiddenPayoff g hg) seed menu
    (∫ z, g z.2 ∂(terminalKernel (fun j => chronologicalStep (π j) K sensor
      (advance (joint K sensor) append)) n ∘ₖ reconstruct) x) =
    value (beliefTransition (joint K sensor)) (hiddenPayoff g) seed menu n x.2 := by
  dsimp only
  rw [physical_payoff K sensor append ha _ g hg D hD, behavioral_attained _ _ ha]
  rfl

end
end PermanssonResearch.PartialObservation
