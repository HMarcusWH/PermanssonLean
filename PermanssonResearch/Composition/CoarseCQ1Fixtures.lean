import PermanssonResearch.Composition.CoarseCQ1Binding
import PermanssonResearch.Composition.QuotientCompositionFixtures
import Mathlib.Tactic

/-! Fixed 1×3 coarse typed sources for the qualified 2×3 fine fixture.
The source is separately supplied and checked, not inferred from a matrix.
The generic 1..2-coordinate literal emitter is unchanged. -/
namespace PermanssonResearch.Composition.CoarseCQ1Fixture

open PermanssonResearch.Composition
open PermanssonResearch.Composition.QuotientFixture
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def mixThree (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteWorldInput 1 3 2 where
  feasible := fun _ _ _ => True
  alpha := fun _ _ a => if a = 0 then p else 1-p
  world := fun _ x a xp => worldRow x a xp
  update := fun _ _ _ _ _ => 1
  alpha_nonneg := by
    intro s x a
    split <;> linarith
  alpha_zero_of_infeasible := by
    intro s x a h
    exact False.elim (h trivial)
  world_nonneg := by
    intro s x a xp
    unfold worldRow
    split_ifs <;> norm_num
  update_nonneg := by intros; norm_num
  alpha_sum_one := by
    intro s x
    simp [Fin.sum_univ_two]
  world_sum_one := by
    intro s x a
    fin_cases x <;> fin_cases a <;> norm_num [worldRow, Fin.sum_univ_three]
  update_sum_one := by
    intros
    simp

def coarseSource0 := mixThree 1 (by norm_num) (by norm_num)
def coarseSource1 := mixThree 0 (by norm_num) (by norm_num)
def coarseSourceA0 := mixThree (9/10) (by norm_num) (by norm_num)
def coarseSourceA1 := coarseSource1

def coarseInputs : CoarseCQ1Inputs 1 3 2 where
  base := coarseSource0
  treated := coarseSource1
  approxBase := coarseSourceA0
  approxTreated := coarseSourceA1
  firstStart := 0
  secondStart := 1

theorem heldThree (p q : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : HeldFixed (mixThree p hp0 hp1) (mixThree q hq0 hq1) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩

theorem coarse_admissible : CoarseSourceAdmissible sixPayload coarseInputs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨heldThree 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
    intro s x a xp sp
    rfl
  · exact heldThree 1 (9/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact heldThree 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨heldThree (9/10) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
    intro s x a xp sp
    rfl

theorem coarse_matrix_checked : CoarseSourceMatrixChecks sixQuotient coarseInputs := by
  unfold CoarseSourceMatrixChecks
  decide +kernel

theorem coarse_checked : checkCoarseCQ1 sixPayload sixQuotient coarseInputs = true := by
  decide +kernel

theorem coarse_composed : ComposedR4Guarantee sixPayload sixPropertyTables sixQuotient ∧
    CoarseCQ1Guarantee sixPayload sixQuotient coarseInputs :=
  coarse_cq1_after_pipeline sixPayload sixPropertyTables sixQuotient coarseInputs
    six_external six_receipts six_property_checked six_quotient_checked coarse_admissible coarse_checked

theorem coarse_eta : inheritedApproxEta sixPayload = (19/100 : ℚ) := by decide +kernel

theorem coarse_wrong_source_rejected :
    checkCoarseCQ1 sixPayload sixQuotient { coarseInputs with treated := coarseSource0 } = false := by
  decide +kernel

theorem coarse_duplicate_witness_rejected :
    checkCoarseCQ1 sixPayload sixQuotient { coarseInputs with secondStart := 0 } = false := by
  decide +kernel

theorem coarse_lower_bound_not_attained_rejected :
    checkCoarseCQ1 sixPayload { sixQuotient with approximateMargin := 299/400 } coarseInputs = false := by
  decide +kernel

/-- A source with a changed inactive P row, but the same induced matrix.
The source label gate must be checked independently of numerical CQ-1. -/
def wrongCoarseTreated : FiniteWorldInput 1 3 2 where
  feasible := fun _ _ _ => True
  alpha := fun _ _ a => if a = 0 then 0 else 1
  world := fun _ x _ xp => worldRow x 1 xp
  update := fun _ _ _ _ _ => 1
  alpha_nonneg := by decide +kernel
  alpha_zero_of_infeasible := by
    intro s x a h
    exact False.elim (h trivial)
  world_nonneg := by decide +kernel
  update_nonneg := by decide +kernel
  alpha_sum_one := by decide +kernel
  world_sum_one := by decide +kernel
  update_sum_one := by decide +kernel

def wrongCoarseInputs : CoarseCQ1Inputs 1 3 2 :=
  { coarseInputs with treated := wrongCoarseTreated }

theorem coarse_wrong_label_numeric_gate_pass :
    checkCoarseCQ1 sixPayload sixQuotient wrongCoarseInputs = true := by
  decide +kernel

theorem coarse_wrong_label_rejected :
    ¬ CoarseSourceAdmissible sixPayload wrongCoarseInputs := by
  intro h
  have hp := h.1.1.2 (0 : Fin 1) (0 : Fin 3) (0 : Fin 2) (0 : Fin 3)
  change (0 : ℚ) = 1 at hp
  norm_num at hp

theorem six_original_correspondence :
    RealizedPairCorrespondence (inducedMatrix source0) (inducedMatrix source1)
      (inducedMatrix coarseSource0) (inducedMatrix coarseSource1)
      sixSubject.region sixSubject.basin sixSubject.comparison sixSubject.propertySet
      sixQuotient.region sixQuotient.basin sixQuotient.comparison sixQuotient.propertySet
      sixSubject.horizon sixSubject.eta sixQuotient.originalMargin :=
  coarse_original_correspondence sixPayload sixQuotient coarseInputs coarse_composed.2

theorem six_approximate_correspondence :
    RealizedPairCorrespondence (inducedMatrix sourceA0) (inducedMatrix sourceA1)
      (inducedMatrix coarseSourceA0) (inducedMatrix coarseSourceA1)
      sixSubject.region sixSubject.basin sixSubject.comparison sixSubject.propertySet
      sixQuotient.region sixQuotient.basin sixQuotient.comparison sixQuotient.propertySet
      sixSubject.horizon (inheritedApproxEta sixPayload) sixQuotient.approximateMargin :=
  coarse_approximate_correspondence sixPayload sixQuotient coarseInputs coarse_composed.2

end PermanssonResearch.Composition.CoarseCQ1Fixture
