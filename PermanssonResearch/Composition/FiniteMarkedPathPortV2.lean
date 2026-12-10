import PermanssonResearch.Composition.EquilibriumSurvivalPort
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! Full finite joint-state-prefix score reflection. Marks may be any fixed
function of the declared joint state. Realized action marks require an augmented
model and are not asserted by this port. -/
namespace PermanssonResearch.Composition.FiniteMarkedPathPortV2
open MeasureTheory ProbabilityTheory PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch ApplicationBridge EquilibriumTransportReceipt
open FinitePrimitiveSurvival ConstitutiveQuasi EquilibriumTransport
open scoped ENNReal BigOperators
set_option autoImplicit false
variable {ns nx na m n : ℕ}
attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov
abbrev History (ns nx T : ℕ) := (i : Finset.Iic T) → State ns nx

theorem transition_pair (w : FiniteWorldInput ns nx na) (y : State ns nx) (T : ℕ) :
    (PermanssonLean.ProbabilitySupport.finitePrefixLaw
        (model w).inducedKernel y T) ⊗ₘ
      (PermanssonLean.ProbabilitySupport.stationaryPrefixKernel
        (model w).inducedKernel T) =
    (PermanssonLean.ProbabilitySupport.finitePrefixLaw
        (model w).inducedKernel y (T+1)).map
      (fun (w : (i : Finset.Iic (T+1)) → State ns nx) =>
        (Preorder.frestrictLe₂ (π := fun _ : ℕ => State ns nx) T.le_succ w,
         w ⟨T+1, Finset.mem_Iic.mpr le_rfl⟩)) := by
  let κ : (k : ℕ) → Kernel ((i : Finset.Iic k) → State ns nx) (State ns nx) :=
    fun k => PermanssonLean.ProbabilitySupport.stationaryPrefixKernel
      (model w).inducedKernel k
  let x₀ := PermanssonLean.ProbabilitySupport.singletonPrefix y
  have hpair := Kernel.partialTraj_compProd_eq_map_traj
    (X := fun _ : ℕ => State ns nx) (κ := κ)
    (a := 0) (b := T) (Nat.zero_le T) (x₀ := x₀)
  have hprefix := congrArg
    (fun K : Kernel ((i : Finset.Iic 0) → State ns nx)
      ((i : Finset.Iic (T+1)) → State ns nx) => K x₀)
    (Kernel.traj_map_frestrictLe (X := fun _ : ℕ => State ns nx)
      (κ := κ) 0 (T+1))
  rw [Kernel.map_apply _ (by fun_prop)] at hprefix
  calc
    (PermanssonLean.ProbabilitySupport.finitePrefixLaw
        (model w).inducedKernel y T) ⊗ₘ
      (PermanssonLean.ProbabilitySupport.stationaryPrefixKernel
        (model w).inducedKernel T) =
      (Kernel.traj κ 0 x₀).map
        (fun w : ℕ → State ns nx => (Preorder.frestrictLe T w, w (T+1))) := by
          simpa [PermanssonLean.ProbabilitySupport.finitePrefixLaw,
            κ, x₀] using hpair
    _ = (PermanssonLean.ProbabilitySupport.finitePrefixLaw
        (model w).inducedKernel y (T+1)).map
      (fun (w : (i : Finset.Iic (T+1)) → State ns nx) =>
        (Preorder.frestrictLe₂ (π := fun _ : ℕ => State ns nx) T.le_succ w,
          w ⟨T+1, Finset.mem_Iic.mpr le_rfl⟩)) := by
          change (Kernel.traj κ 0 x₀).map
              (fun w : ℕ → State ns nx => (Preorder.frestrictLe T w, w (T+1))) =
            (Kernel.partialTraj (X := fun _ : ℕ => State ns nx) κ 0 (T+1) x₀).map
              (fun w : ((i : Finset.Iic (T+1)) → State ns nx) =>
                (Preorder.frestrictLe₂ (π := fun _ : ℕ => State ns nx) T.le_succ w,
                  w ⟨T+1, Finset.mem_Iic.mpr le_rfl⟩))
          rw [← hprefix]
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
          rfl


private def prefixPair {ns nx : ℕ} (T : ℕ) :
    ((i : Finset.Iic (T+1)) → State ns nx) →
      (((i : Finset.Iic T) → State ns nx) × State ns nx) :=
  fun w => (Preorder.frestrictLe₂ (π := fun _ : ℕ => State ns nx) T.le_succ w,
    w ⟨T+1, Finset.mem_Iic.mpr le_rfl⟩)

private theorem prefixPair_injective {ns nx : ℕ} (T : ℕ) :
    Function.Injective (prefixPair (ns := ns) (nx := nx) T) := by
  intro w v h
  have hp := congrArg Prod.fst h
  have hl := congrArg Prod.snd h
  funext i
  by_cases hi : (i : ℕ) ≤ T
  · have hpoint := congrFun hp ⟨(i : ℕ), Finset.mem_Iic.mpr hi⟩
    simpa [prefixPair, Preorder.frestrictLe₂] using hpoint
  · have hibound : (i : ℕ) ≤ T+1 := Finset.mem_Iic.mp i.property
    have hieq : (i : ℕ) = T+1 := by omega
    have heq : i = ⟨T+1, Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext hieq
    simpa [prefixPair, heq] using hl

/-- An atom of the canonical T+1-prefix has precisely the previous atom
mass multiplied by the certified rational transition probability. -/
theorem singleton_succ (input : FiniteWorldInput ns nx na) (y : State ns nx) (T : ℕ)
    (w : (i : Finset.Iic (T+1)) → State ns nx) :
    PermanssonLean.ProbabilitySupport.finitePrefixLaw
      (model input).inducedKernel y (T+1) {w} =
    PermanssonLean.ProbabilitySupport.finitePrefixLaw
      (model input).inducedKernel y T
      {Preorder.frestrictLe₂ (π := fun _ : ℕ => State ns nx) T.le_succ w} *
    ENNReal.ofReal (input.inducedAtom
      (w ⟨T, Finset.mem_Iic.mpr T.le_succ⟩)
      (w ⟨T+1, Finset.mem_Iic.mpr le_rfl⟩) : ℝ) := by
  classical
  let pre := Preorder.frestrictLe₂ (π := fun _ : ℕ => State ns nx) T.le_succ w
  let z := w ⟨T+1, Finset.mem_Iic.mpr le_rfl⟩
  let μ := PermanssonLean.ProbabilitySupport.finitePrefixLaw
    (model input).inducedKernel y T
  let ν := PermanssonLean.ProbabilitySupport.finitePrefixLaw
    (model input).inducedKernel y (T+1)
  let κ := PermanssonLean.ProbabilitySupport.stationaryPrefixKernel
    (model input).inducedKernel T
  have hpair := congrArg
    (fun ρ : Measure (((i : Finset.Iic T) → State ns nx) × State ns nx) =>
      ρ {(pre, z)})
    (transition_pair input y T)
  change (μ ⊗ₘ κ) {(pre,z)} =
    (ν.map (prefixPair T)) {(pre,z)} at hpair
  have hpre : prefixPair (ns := ns) (nx := nx) T ⁻¹' {(pre,z)} = {w} := by
    ext u
    change prefixPair T u = prefixPair T w ↔ u = w
    exact (prefixPair_injective T).eq_iff
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (pre,z)),
    hpre] at hpair
  have hprod : ({pre} ×ˢ {z} : Set (((i : Finset.Iic T) → State ns nx) × State ns nx)) =
      {(pre,z)} := by
    ext p
    rcases p with ⟨a,b⟩
    simp
  rw [← hprod, Measure.compProd_apply_prod
    (measurableSet_singleton pre) (measurableSet_singleton z)] at hpair
  rw [lintegral_singleton' (Kernel.measurable_coe κ
    (measurableSet_singleton z)) pre] at hpair
  have hstep : κ pre {z} =
      ENNReal.ofReal (input.inducedAtom
        (w ⟨T, Finset.mem_Iic.mpr T.le_succ⟩)
        (w ⟨T+1, Finset.mem_Iic.mpr le_rfl⟩) : ℝ) := by
    change (model input).inducedKernel
      (w ⟨T, Finset.mem_Iic.mpr T.le_succ⟩) {z} = _
    exact primitive_atom input _ _
  change ν {w} = μ {pre} * _
  rw [← hstep, mul_comm]
  exact hpair.symm


def weight (w : FiniteWorldInput ns nx na) : (T : ℕ) → History ns nx T → ℚ
  | 0, _ => 1
  | T+1, h => weight w T (Preorder.frestrictLe₂ (π := fun _ : ℕ => State ns nx) T.le_succ h) *
      w.inducedAtom (h ⟨T, Finset.mem_Iic.mpr T.le_succ⟩)
        (h ⟨T+1, Finset.mem_Iic.mpr le_rfl⟩)

theorem weight_nonneg (w : FiniteWorldInput ns nx na) (T : ℕ) (h : History ns nx T) :
    0 ≤ weight w T h := by
  induction T with
  | zero => simp [weight]
  | succ T ih =>
      rw [weight]
      exact mul_nonneg (ih _) (w.inducedAtom_nonneg _ _)

theorem atom_weight (w : FiniteWorldInput ns nx na) (y : State ns nx) :
    ∀ (T : ℕ) (h : History ns nx T),
      ProbabilitySupport.finitePrefixLaw (model w).inducedKernel y T {h} =
        if h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le T)⟩ = y then
          ENNReal.ofReal (weight w T h : ℝ) else 0 := by
  intro T
  induction T with
  | zero =>
      intro h
      simp only [ProbabilitySupport.finitePrefixLaw, Kernel.partialTraj_self, Kernel.id_apply]
      rw [Measure.dirac_apply' _ (measurableSet_singleton h)]
      have eq : h = ProbabilitySupport.singletonPrefix y ↔
          h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le 0)⟩ = y := by
        constructor
        · intro hh; rw [hh]; rfl
        · intro hh; funext i
          have hi : i = ⟨0, Finset.mem_Iic.mpr (Nat.zero_le 0)⟩ :=
            Subtype.ext (Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.property))
          rw [hi]; exact hh
      by_cases hh : h = ProbabilitySupport.singletonPrefix y
      · have hy := eq.mp hh
        rw [if_pos hy, hh]
        simp [weight]
      · have hy : h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le 0)⟩ ≠ y :=
          fun h0 => hh (eq.mpr h0)
        rw [if_neg hy]
        simp [Pi.single_apply, hh, Ne.symm hh]
  | succ T ih =>
      intro h
      rw [singleton_succ, ih, weight]
      have hz : (Preorder.frestrictLe₂ (π := fun _ : ℕ => State ns nx) T.le_succ h)
          ⟨0, Finset.mem_Iic.mpr (Nat.zero_le T)⟩ =
          h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le (T+1))⟩ := rfl
      rw [hz]
      by_cases hy : h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le (T+1))⟩ = y
      · have hnonneg : 0 ≤ (weight w T
            (Preorder.frestrictLe₂ (π := fun _ : ℕ => State ns nx) T.le_succ h) : ℝ) := by
          exact_mod_cast weight_nonneg w T
            (Preorder.frestrictLe₂ (π := fun _ : ℕ => State ns nx) T.le_succ h)
        simp only [hy, ite_true, Rat.cast_mul]
        exact (ENNReal.ofReal_mul hnonneg).symm
      · simp [hy]

def value (w : FiniteWorldInput ns nx na) (T : ℕ) (f : History ns nx T → ℚ)
    (y : State ns nx) : ℚ :=
  ∑ h, (if h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le T)⟩ = y then weight w T h else 0) * f h

noncomputable def property (T : ℕ) (f : History ns nx T → ℚ)
    (h0 : ∀ h, 0 ≤ f h) (h1 : ∀ h, f h ≤ 1) : FinitePathProperty (State ns nx) T where
  score h := (f h : ℝ)
  measurable_score := Measurable.of_discrete
  score_nonneg h := by exact_mod_cast h0 h
  score_le_one h := by exact_mod_cast h1 h

theorem actual_value (w : FiniteWorldInput ns nx na) (T : ℕ) (f : History ns nx T → ℚ)
    (h0 : ∀ h, 0 ≤ f h) (h1 : ∀ h, f h ≤ 1) (y : State ns nx) :
    (property T f h0 h1).fromKernel T (model w).inducedKernel y = (value w T f y : ℝ) := by
  classical
  change (∫ h, (f h : ℝ) ∂ProbabilitySupport.finitePrefixLaw (model w).inducedKernel y T) = _
  rw [integral_fintype (Integrable.of_finite)]
  simp only [value, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [Measure.real, atom_weight]
  by_cases hy : h ⟨0, Finset.mem_Iic.mpr (Nat.zero_le T)⟩ = y
  · simp [hy, ENNReal.toReal_ofReal (show 0 ≤ (weight w T h : ℝ) by exact_mod_cast weight_nonneg w T h)]
  · simp [hy]

def effect (w v : FiniteWorldInput ns nx na) (ok : w.feasible = v.feasible)
    (T : ℕ) (f : History ns nx T → ℚ) (y : State ns nx) : ℚ :=
  |value w T f y - value (replaceAction w v ok) T f y|

theorem actual_effect (w v : FiniteWorldInput ns nx na) (ok : w.feasible = v.feasible)
    (T : ℕ) (f : History ns nx T → ℚ) (h0 : ∀ h, 0 ≤ f h) (h1 : ∀ h, f h ≤ 1)
    (y : State ns nx) :
    constitutiveEffect (model w) ((property T f h0 h1).toRegimeProperty T) (treatment w v) y =
      (effect w v ok T f y : ℝ) := by
  unfold constitutiveEffect
  have baseline := finitePathExpectation_eq_baselineProperty (model w) y T (property T f h0 h1)
  have treated := finitePathExpectation_eq_baselineProperty (model (replaceAction w v ok)) y T
    (property T f h0 h1)
  change dist (baselinePropertyValue _ (model w) y)
    (baselinePropertyValue _ (model (replaceAction w v ok)) y) = _
  rw [← baseline, ← treated, actual_value, actual_value, Real.dist_eq]
  simp [effect]

structure Subject (ns nx m n : ℕ) where
  rows : Receipt ns nx m n
  comparison : Finset (State ns nx)
  horizon : ℕ
  score : History ns nx horizon → ℚ
  nonneg : ∀ h, 0 ≤ score h
  le_one : ∀ h, score h ≤ 1
  first : State ns nx
  second : State ns nx
  first_mem : first ∈ comparison
  second_mem : second ∈ comparison
  two_starts : first ≠ second
  referenceMargin : ℚ

def Premises (s : Subject ns nx m n) : Prop := Checks s.rows ∧
  ∀ z ∈ s.comparison, s.referenceMargin ≤ effect s.rows.refBase s.rows.refAction
    s.rows.referenceFeasible s.horizon s.score z

instance (s : Subject ns nx m n) : Decidable (Premises s) := by
  unfold Premises
  infer_instance

def Guarantee (s : Subject ns nx m n) : Prop :=
  (s.referenceMargin : ℝ) - ((prefixLoss s.rows.baseErrors s.horizon : ℝ) +
    (prefixLoss s.rows.treatedErrors s.horizon : ℝ)) ≤
  constitutiveMargin (model s.rows.approxBase) (specification s.comparison) _
    ((property s.horizon s.score s.nonneg s.le_one).toRegimeProperty s.horizon)
    ((pair s.rows.refBase s.rows.refAction s.rows.approxBase s.rows.approxAction).comparisonSet _
      (domain s.rows.refBase s.comparison s.first s.second s.first_mem s.second_mem s.two_starts))
    (treatment s.rows.approxBase s.rows.approxAction)

theorem r6Edge (s : Subject ns nx m n) :
    ExactLink (⟨s, Premises⟩ : Judgement _) ⟨s, Guarantee⟩ where
  sameSubject := rfl
  entails d h := by
    have ref : (d.referenceMargin : ℝ) ≤ constitutiveMargin (model d.rows.refBase)
        (specification d.comparison) _
        ((property d.horizon d.score d.nonneg d.le_one).toRegimeProperty d.horizon)
        (domain d.rows.refBase d.comparison d.first d.second d.first_mem d.second_mem d.two_starts)
        (treatment d.rows.refBase d.rows.refAction) := by
      unfold constitutiveMargin
      refine le_csInf ⟨_, d.first, d.first_mem, rfl⟩ ?_
      rintro a ⟨z, hz, rfl⟩
      rw [actual_effect _ _ d.rows.referenceFeasible]
      exact_mod_cast h.2 z hz
    exact (sub_le_sub_right ref _).trans
      (checked_equilibrium_transport d.rows (decide_eq_true h.1) (specification d.comparison)
        (domain d.rows.refBase d.comparison d.first d.second d.first_mem d.second_mem d.two_starts)
        d.horizon (property d.horizon d.score d.nonneg d.le_one)).2.2

theorem checked_port (s : Subject ns nx m n) (h : decide (Premises s) = true) : Guarantee s :=
  (exactLink_transport (r6Edge s)).implication (show Premises s from of_decide_eq_true h)

end PermanssonResearch.Composition.FiniteMarkedPathPortV2
