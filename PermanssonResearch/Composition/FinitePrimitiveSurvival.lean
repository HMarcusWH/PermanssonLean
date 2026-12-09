import PermanssonResearch.ApplicationBridge.EquilibriumTransportReceipt
import PermanssonLean.Regime.SurvivalBridge

namespace PermanssonResearch.Composition.FinitePrimitiveSurvival

open MeasureTheory ProbabilityTheory PermanssonLean PermanssonLean.RegimeSpecification
open PermanssonResearch.ApplicationBridge PermanssonResearch.ConstitutiveQuasi
open EquilibriumTransportReceipt
open scoped ENNReal BigOperators
set_option autoImplicit false
variable {ns nx na : ℕ}

theorem atom {D : Type*} [MeasurableSpace D] [DiscreteMeasurableSpace D]
    {n : ℕ} (p : D → Fin n → ℚ) (hp : ∀ i, ApproxEquilibrium.Simplex (p i))
    (i : D) (z : Fin n) : literalKernel p hp i {z} = ENNReal.ofReal (p i z : ℝ) :=
  ActionTrace.Row.measure_singleton _ _

theorem primitive_atom (w : FiniteWorldInput ns nx na) (y z : State ns nx) :
    (model w).inducedKernel y {z} = ENNReal.ofReal (w.inducedAtom y z : ℝ) := by
  classical
  rw [StrategicWorldModel.inducedKernel_apply _ _ (measurableSet_singleton z)]
  have split (xp : Fin nx) : {s : Fin ns | (s,xp) ∈ ({z} : Set (State ns nx))} =
      if xp = z.2 then {z.1} else ∅ := by
    rcases z with ⟨s,x⟩
    ext t
    by_cases h : xp = x <;> simp [h, Prod.mk.injEq]
  simp_rw [lintegral_fintype, split]
  simp only [model, atom, FiniteWorldInput.inducedAtom, FiniteWorldInput.controlledAtom,
    Rat.cast_sum, Rat.cast_mul]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro a _
    simp [apply_ite, atom, actionRows, worldRows, updateRows, ENNReal.ofReal_mul,
      show ∀ a, 0 ≤ (w.alpha y.1 y.2 a : ℝ) by exact_mod_cast w.alpha_nonneg y.1 y.2,
      show ∀ a xp, 0 ≤ (w.world y.1 y.2 a xp : ℝ) by exact_mod_cast w.world_nonneg y.1 y.2,
      mul_comm]
  · intro a _
    exact_mod_cast mul_nonneg (w.alpha_nonneg y.1 y.2 a) (w.controlledAtom_nonneg a y z)

noncomputable def specification (Q : Finset (State ns nx)) : RegimeSpecification (State ns nx) Bool where
  region := Q
  basin := Q
  region_measurable := MeasurableSet.of_discrete
  basin_measurable := MeasurableSet.of_discrete
  basin_subset_region := Set.Subset.rfl
  descriptor y := decide (y ∈ Q)
  descriptor_measurable := Measurable.of_discrete
  target := ⟨Measure.dirac true, inferInstance⟩
  convergenceMode := ConvergenceMode.almostSureWeak _ Bool

def survive (w : FiniteWorldInput ns nx na) (Q : Finset (State ns nx)) : ℕ → State ns nx → ℚ
  | 0, y => if y ∈ Q then 1 else 0
  | n+1, y => if y ∈ Q then ∑ z ∈ Q, w.inducedAtom y z * survive w Q n z else 0

theorem survive_nonneg (w : FiniteWorldInput ns nx na) (Q : Finset (State ns nx))
    (n : ℕ) (y : State ns nx) : 0 ≤ survive w Q n y := by
  induction n generalizing y with
  | zero => simp [survive]; split <;> norm_num
  | succ n ih =>
    simp only [survive]
    split
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (w.inducedAtom_nonneg y z) (ih z)
    · exact le_rfl

theorem killed_value (w : FiniteWorldInput ns nx na) (Q : Finset (State ns nx))
    (n : ℕ) (y : State ns nx) (hy : y ∈ Q) :
    killedSurvivalMass (model w) (specification Q) n y = ENNReal.ofReal (survive w Q n y : ℝ) := by
  classical
  let K := killedKernel (model w) (specification Q)
  induction n generalizing y with
  | zero =>
    rw [killedSurvivalMass_zero _ _ hy]
    simp [survive, hy]
  | succ n ih =>
    change (K^(n+1)) y (specification Q).region = _
    rw [show K^(n+1) = K^(1+n) by rw [Nat.add_comm n 1], Kernel.pow_add_apply_eq_lintegral K 1 n y (specification Q).region_measurable,
      pow_one, lintegral_fintype]
    simp only [survive, if_pos hy, Rat.cast_sum, Rat.cast_mul]
    rw [ENNReal.ofReal_sum_of_nonneg (fun z hz =>
      mul_nonneg (by exact_mod_cast w.inducedAtom_nonneg y z) (by exact_mod_cast survive_nonneg w Q n z))]
    rw [← Finset.sum_subset (Finset.subset_univ Q)]
    · apply Finset.sum_congr rfl
      intro z hz
      have hk : K y {z} = ENNReal.ofReal (w.inducedAtom y z : ℝ) := by
        rw [show K = _ from rfl, killedKernel_apply _ _ _ (measurableSet_singleton z)]
        have eq : ({z} : Set _) ∩ (specification Q).region = {z} :=
          Set.inter_eq_left.mpr ((Set.singleton_subset_iff).mpr hz)
        rw [eq, primitive_atom]
      rw [hk, show (K^n) z (specification Q).region = _ from ih z hz,
        ENNReal.ofReal_mul (by exact_mod_cast w.inducedAtom_nonneg y z), mul_comm]
    · intro z _ hz
      have empty : ({z} : Set _) ∩ (specification Q).region = ∅ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.notMem_empty, iff_false]
        rintro ⟨rfl,h⟩
        exact hz h
      rw [show K = killedKernel (model w) (specification Q) from rfl,
        killedKernel_apply _ _ _ (measurableSet_singleton z), empty]
      simp

theorem actual_value (w : FiniteWorldInput ns nx na) (Q : Finset (State ns nx))
    (n : ℕ) (y : State ns nx) :
    survivalProbability (model w) (specification Q) y n = ENNReal.ofReal (survive w Q n y : ℝ) := by
  by_cases hy : y ∈ Q
  · rw [survivalProbability_eq_killedSurvivalMass _ _ _ hy, killed_value w Q n y hy]
  · have zero : survive w Q n y = 0 := by cases n <;> simp [survive, hy]
    rw [zero]
    simp only [Rat.cast_zero, ENNReal.ofReal_zero]
    apply le_antisymm _ bot_le
    change (model w).pathLaw (Measure.dirac y) (survivesThroughSet (specification Q) n) ≤ 0
    calc
      _ ≤ (model w).pathLaw (Measure.dirac y)
          ((fun h => h 0) ⁻¹' (specification Q).region) := by
            apply measure_mono
            intro path (hp : path ∈ survivesThroughSet (specification Q) n)
            exact hp 0 (Nat.zero_le _)
      _ = 0 := by
        rw [← Measure.map_apply (measurable_pi_apply 0) (specification Q).region_measurable,
          StrategicWorldModel.pathLaw_eval_zero, Measure.dirac_apply' _ (specification Q).region_measurable]
        exact Set.indicator_of_notMem hy _

end PermanssonResearch.Composition.FinitePrimitiveSurvival
