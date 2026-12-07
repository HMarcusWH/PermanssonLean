import PermanssonResearch.Composition.CoarseCQ1Binding
import PermanssonResearch.Quotient.GeometricMargin

/-! R4c1: literal finite fiber defects bound the actual projected prefix law.
This is a finite realized-matrix bridge, not an assertion that the projected
process is Markov or that a coarse factorization is identified. -/
namespace PermanssonResearch.Composition

open MeasureTheory ProbabilityTheory
open PermanssonLean PermanssonLean.ProbabilitySupport PermanssonLean.RegimeSpecification
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ApplicationBridge.ExitReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ApplicationBridge.QuantitativeReceipt
open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt
open PermanssonResearch.ApplicationBridge.QuotientReceipt
open PermanssonResearch.ReverseSolver
open PermanssonResearch.ReverseSolver.FiniteStrategicRealization
open PermanssonResearch.ReverseSolver.FiniteStrategicPathBridge
open PermanssonResearch.Quotient
open PermanssonResearch.ConstitutiveQuasi
set_option autoImplicit false
attribute [local instance] StrategicWorldModel.inducedKernel_isMarkov

variable {n m : ℕ}

def fiberMass (K : RationalMarkovMatrix n) (q : Fin n → Fin m)
    (y : Fin n) (c : Fin m) : ℚ :=
  ∑ z ∈ Finset.univ.filter (fun z => q z = c), K.entry y z

def projectedRowTV (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (y : Fin n) : ℚ :=
  (∑ c, |fiberMass K q y c - C.entry (q y) c|) / 2

def ApproxRoleChecks (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (δ : ℚ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧ ∀ y, projectedRowTV K C q y ≤ δ

instance (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (δ : ℚ) : Decidable (ApproxRoleChecks K C q δ) := by
  unfold ApproxRoleChecks
  infer_instance

def checkApproxRole (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (δ : ℚ) : Bool :=
  decide (ApproxRoleChecks K C q δ)

theorem checkApproxRole_sound (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (δ : ℚ) (h : checkApproxRole K C q δ = true) :
    ApproxRoleChecks K C q δ := of_decide_eq_true h

theorem fiberMass_sum (K : RationalMarkovMatrix n) (q : Fin n → Fin m)
    (y : Fin n) : ∑ c, fiberMass K q y c = 1 := by
  classical
  unfold fiberMass
  rw [Finset.sum_fiberwise Finset.univ q]
  exact K.row_sum_one y

def realizedProjection (q : Fin n → Fin m) :
    JointState Unit (Fin n) → JointState Unit (Fin m) :=
  fun y => decode (q (encode y))

theorem realizedProjection_measurable (q : Fin n → Fin m) :
    Measurable (realizedProjection q) := Measurable.of_discrete

open Classical in
/-- All fine rows are projected by their actual fiber mass, not by a
representative of the source fiber. -/
theorem projected_kernel_real (K : RationalMarkovMatrix n) (q : Fin n → Fin m)
    (y : Fin n) (E : Set (JointState Unit (Fin m))) :
    (((realizedModel K).inducedKernel (decode y)).map (realizedProjection q)).real E =
      ∑ c ∈ Finset.univ.filter (fun c => decode c ∈ E), (fiberMass K q y c : ℝ) := by
  classical
  rw [map_measureReal_apply (realizedProjection_measurable q) MeasurableSet.of_discrete,
    realized_kernel_real]
  let F : Finset (Fin n) := Finset.univ.filter (fun z => decode (q z) ∈ E)
  let D : Finset (Fin m) := Finset.univ.filter (fun c => decode c ∈ E)
  change (∑ z ∈ F, (K.entry y z : ℝ)) = ∑ c ∈ D, (fiberMass K q y c : ℝ)
  rw [← Finset.sum_fiberwise F q]
  calc
    _ = ∑ c : Fin m, if c ∈ D then (fiberMass K q y c : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : decode c ∈ E
      · have hcD : c ∈ D := by simp [D, hc]
        have hf : F.filter (fun z => q z = c) =
            Finset.univ.filter (fun z => q z = c) := by
          ext z
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun hz => hz.2
          · intro hz
            exact ⟨by simpa [hz] using hc, hz⟩
        rw [if_pos hcD, hf]
        unfold fiberMass
        push_cast <;> exact Finset.sum_congr (by ext z; simp) (fun _ _ => rfl)
      · have hcD : c ∉ D := by simp [D, hc]
        rw [if_neg hcD]
        apply Finset.sum_eq_zero
        intro z hz
        have h := Finset.mem_filter.mp hz
        have he : decode (q z) ∈ E := (Finset.mem_filter.mp h.1).2
        exact False.elim (hc (by simpa [h.2] using he))
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      have hD : c ∈ D ↔ decode c ∈ E := by simp [D]
      by_cases hc : decode c ∈ E
      · have hcD : c ∈ D := hD.mpr hc
        simp only [if_pos hcD, if_pos hc]
      · have hcD : c ∉ D := fun h => hc (hD.mp h)
        simp only [if_neg hcD, if_neg hc]

/-- Reflection of half-L1 fiber discrepancy into actual event TV. -/
theorem realized_projected_eventTV_le (K : RationalMarkovMatrix n)
    (C : RationalMarkovMatrix m) (q : Fin n → Fin m) (y : Fin n) :
    eventTotalVariation
      (((realizedModel K).inducedKernel (decode y)).map (realizedProjection q))
      ((realizedModel C).inducedKernel (decode (q y))) ≤ (projectedRowTV K C q y : ℝ) := by
  classical
  unfold eventTotalVariation
  apply csSup_le (eventTVCandidates_nonempty _ _)
  rintro r ⟨E, -, rfl⟩
  rw [projected_kernel_real, realized_kernel_real, ← Finset.sum_sub_distrib]
  have hzero : ∑ c, ((fiberMass K q y c : ℝ) - (C.entry (q y) c : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hK : (∑ c, (fiberMass K q y c : ℝ)) = 1 := by
      exact_mod_cast fiberMass_sum K q y
    have hC : (∑ c, (C.entry (q y) c : ℝ)) = 1 := by
      exact_mod_cast C.row_sum_one (q y)
    rw [hK, hC]
    ring
  have h := abs_sum_le_half_of_sum_zero _ hzero (Finset.univ.filter (fun c => decode c ∈ E))
  unfold projectedRowTV
  push_cast
  exact h

theorem checked_quotient_defect (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (δ : ℚ) (h : checkApproxRole K C q δ = true) :
    HasQuotientDefect (realizedProjection q) (realizedModel K).inducedKernel
      (realizedModel C).inducedKernel (δ : ℝ) := by
  intro w
  have hw : w = decode (encode w) := (decode_encode w).symm
  rw [hw]
  exact (realized_projected_eventTV_le K C q (encode w)).trans
    (by exact_mod_cast (checkApproxRole_sound K C q δ h).2.2 (encode w))

/-- The actual compressed fine history may have memory. Use the existing
geometric common-subkernel theorem, not a purported Markov projected chain. -/
theorem checked_projected_prefix_tv (K : RationalMarkovMatrix n) (C : RationalMarkovMatrix m)
    (q : Fin n → Fin m) (δ : ℚ) (h : checkApproxRole K C q δ = true)
    (y : Fin n) (T : ℕ) :
    eventTotalVariation
      ((finitePrefixLaw (realizedModel K).inducedKernel (decode y) T).map
        (prefixMap (realizedProjection q) T))
      (finitePrefixLaw (realizedModel C).inducedKernel (decode (q y)) T) ≤ (env δ T : ℝ) := by
  have hd := checkApproxRole_sound K C q δ h
  have hb := approxQuotient_prefix_tv_le_geometric
    (realizedProjection_measurable q) (realizedModel K).inducedKernel
    (realizedModel C).inducedKernel (by exact_mod_cast hd.1) (by exact_mod_cast hd.2.1)
    (checked_quotient_defect K C q δ h) (decode y) T
  change _ ≤ geometricTVEnvelope (δ : ℝ) T at hb
  rw [geometricTVEnvelope_cast] at hb
  exact hb

theorem prefixSet_preimage_projection (q : Fin n → Fin m)
    (Q : Finset (Fin m)) (T : ℕ) :
    prefixMap (realizedProjection q) T ⁻¹' prefixSet Q T =
      prefixSet (liftRegion q Q) T := by
  ext w
  simp [prefixMap, realizedProjection, prefixSet, liftRegion, encode, decode]

theorem prefixLaw_real_value (K : RationalMarkovMatrix n) (Q : Finset (Fin n))
    (y : Fin n) (T : ℕ) :
    (finitePrefixLaw (realizedModel K).inducedKernel (decode y) T).real (prefixSet Q T) =
      boundPrefixValue K Q T y := by
  rw [← pathLaw_finitePrefix_eq (realizedModel K) (decode y) T,
    map_measureReal_apply (Preorder.measurable_frestrictLe T) (measurableSet_prefixSet Q T),
    frestrict_prefixSet, survival_actual]
  unfold boundPrefixValue
  rw [baseline_value]
  simp [survival]

/-- The actual prefix-indicator property descends by a complete fiber preimage. -/
theorem checked_projected_property_bound (K : RationalMarkovMatrix n)
    (C : RationalMarkovMatrix m) (q : Fin n → Fin m) (δ : ℚ)
    (h : checkApproxRole K C q δ = true) (Q : Finset (Fin m)) (y : Fin n) (T : ℕ) :
    |boundPrefixValue K (liftRegion q Q) T y - boundPrefixValue C Q T (q y)| ≤
      (env δ T : ℝ) := by
  let μ := finitePrefixLaw (realizedModel K).inducedKernel (decode y) T
  let ν := finitePrefixLaw (realizedModel C).inducedKernel (decode (q y)) T
  let f := prefixMap (realizedProjection q) T
  have hf : Measurable f := measurable_prefixMap (realizedProjection_measurable q) T
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  haveI : IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hp := abs_measureReal_sub_le_eventTotalVariation (μ.map f) ν
    (measurableSet_prefixSet Q T)
  have ht := checked_projected_prefix_tv K C q δ h y T
  have hv := hp.trans ht
  change |(μ.map f).real (prefixSet Q T) - ν.real (prefixSet Q T)| ≤ _ at hv
  rw [map_measureReal_apply hf (measurableSet_prefixSet Q T)] at hv
  change |μ.real (prefixMap (realizedProjection q) T ⁻¹' prefixSet Q T) -
    ν.real (prefixSet Q T)| ≤ _ at hv
  rw [prefixSet_preimage_projection] at hv
  dsimp [μ, ν] at hv
  rw [prefixLaw_real_value, prefixLaw_real_value] at hv
  exact hv

/-- A same-property three-edge chain; no independent-error assumption. -/
theorem quotient_three_edge_budget (f g c d x z y : ℝ)
    (hf : |f-c| ≤ x) (hfg : |f-g| ≤ z) (hg : |g-d| ≤ y) :
    |c-d| ≤ x+z+y := by
  calc
    |c-d| ≤ |c-f| + |f-d| := abs_sub_le _ _ _
    _ ≤ |c-f| + (|f-g| + |g-d|) := by
      have hstep : |f-d| ≤ |f-g| + |g-d| := abs_sub_le f g d
      linarith
    _ ≤ x+z+y := by
      rw [abs_sub_comm c f]
      linarith

end PermanssonResearch.Composition
