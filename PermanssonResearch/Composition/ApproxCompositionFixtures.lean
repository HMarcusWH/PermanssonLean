import PermanssonResearch.Composition.ApproxQuotientComposition
import PermanssonResearch.Composition.ApproxQuotientFixtures

/-! Same six-to-three typed models as the R4c numeric nontrivial fixture.
Only alpha changes. The two hidden strategic fibers have genuinely different
baseline successors. Coarse matrices are independently supplied sources.
All four defects are nonzero and the two coarse margins differ from the fine
ones. -/
namespace PermanssonResearch.Composition.ApproxCompositionFixture

open PermanssonResearch.Composition
open PermanssonResearch.Composition.QuotientFixture
open PermanssonResearch.Composition.CoarseCQ1Fixture
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def fineVary (p r : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : FiniteWorldInput 2 3 2 where
  feasible := fun _ _ _ => True
  alpha := fun s x a => if s = 1 ∧ x = 0 then (if a = 0 then r else 1-r)
    else (if a = 0 then p else 1-p)
  world := fun _ x a xp => worldRow x a xp
  update := fun s _ _ _ sp => if sp = s then 1 else 0
  alpha_nonneg := by
    intro s x a
    split_ifs <;> linarith
  alpha_zero_of_infeasible := by
    intro s x a h
    exact False.elim (h trivial)
  world_nonneg := by
    intro s x a xp
    unfold worldRow
    split_ifs <;> norm_num
  update_nonneg := by
    intro s x a xp sp
    split <;> norm_num
  alpha_sum_one := by
    intro s x
    simp [Fin.sum_univ_two] <;> split_ifs <;> ring
  world_sum_one := by
    intro s x a
    fin_cases x <;> fin_cases a <;> norm_num [worldRow, Fin.sum_univ_three]
  update_sum_one := by
    intro s x a xp
    fin_cases s <;> norm_num [Fin.sum_univ_two]

def coarseVary (p r : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : FiniteWorldInput 1 3 2 where
  feasible := fun _ _ _ => True
  alpha := fun _ x a => if x = 0 then (if a = 0 then r else 1-r)
    else (if a = 0 then p else 1-p)
  world := fun _ x a xp => worldRow x a xp
  update := fun _ _ _ _ _ => 1
  alpha_nonneg := by
    intro s x a
    split_ifs <;> linarith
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
    simp [Fin.sum_univ_two] <;> split_ifs <;> ring
  world_sum_one := by
    intro s x a
    fin_cases x <;> fin_cases a <;> norm_num [worldRow, Fin.sum_univ_three]
  update_sum_one := by
    intros
    simp

def fine0 := fineVary 1 (19/20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def fine1 := source1
def fineA0 := fineVary (9/10) (17/20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def fineA1 := sourceA1
def coarseK0 := coarseVary 1 (19/20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def coarseK1 := coarseVary 0 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def coarseKA0 := coarseVary (9/10) (17/20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def coarseKA1 := coarseVary 0 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def approxSubject : FiniteProviderSubject 2 3 2 :=
  { sixSubject with
    base := fine0
    treated := fine1
    approxBase := fineA0
    approxTreated := fineA1
    kappa := 361/400 }

def approxPayload : FiniteProviderPayload 2 3 2 where
  subject := approxSubject
  receipt := {
    K0 := inducedMatrix fine0
    K1 := inducedMatrix fine1
    A0 := inducedMatrix fineA0
    A1 := inducedMatrix fineA1
    baseTable := fun _ _ => 1
    treatedTable := fun _ _ => 1
    delta0 := 1/10
    deltaJ := 0 }

def approxFineTables : PrefixBudgetTables 6 where
  originalBase := fun t y => survival (inducedMatrix fine0) sixQ t y
  originalTreated := fun t y => survival (inducedMatrix fine1) sixQ t y
  approximateBase := fun t y => survival (inducedMatrix fineA0) sixQ t y
  approximateTreated := fun t y => survival (inducedMatrix fineA1) sixQ t y

def approxCoarseInputs : CoarseCQ1Inputs 1 3 2 where
  base := coarseK0
  treated := coarseK1
  approxBase := coarseKA0
  approxTreated := coarseKA1
  firstStart := 0
  secondStart := 1

def approxGeometry : ExactQuotientData 2 3 1 3 :=
  { sixQuotient with
    K0 := inducedMatrix coarseK0
    K1 := inducedMatrix coarseK1
    A0 := inducedMatrix coarseKA0
    A1 := inducedMatrix coarseKA1
    propertyTables := {
      originalBase := fun t y => survival (inducedMatrix coarseK0) {0,1} t y
      originalTreated := fun t y => survival (inducedMatrix coarseK1) {0,1} t y
      approximateBase := fun t y => survival (inducedMatrix coarseKA0) {0,1} t y
      approximateTreated := fun t y => survival (inducedMatrix coarseKA1) {0,1} t y }
    originalMargin := 361/400
    approximateMargin := 289/400 }

def approxData : ApproxQuotientData 2 3 1 3 where
  geometry := approxGeometry
  defect0 := 1/20
  defectJ := 1/10
  defectA0 := 1/20
  defectAJ := 1/5
  coarseOriginalMargin := 357/400
  coarseApproximateMargin := 273/400

theorem approx_original : originalAdmissible approxSubject := by
  refine ⟨⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩, ?_⟩
  intro s x a xp sp
  rfl

theorem approx_approximate : approximateAdmissible approxSubject := by
  refine ⟨⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩, ?_⟩
  refine ⟨⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩, ?_⟩
  intro s x a xp sp
  rfl

theorem approx_coarse_admissible : CoarseSourceAdmissible approxPayload approxCoarseInputs := by
  refine ⟨?_, ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩, ?_⟩
  · refine ⟨⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩, ?_⟩
    intro s x a xp sp
    rfl
  · refine ⟨⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩, ?_⟩
    intro s x a xp sp
    rfl

theorem approx_matrix : MatrixChecks approxPayload := by
  unfold MatrixChecks
  decide +kernel

theorem approx_survival : SurvivalChecks approxPayload := by
  unfold SurvivalChecks
  decide +kernel

theorem approx_cq1 : CQ1ReceiptValid approxPayload := by
  unfold CQ1ReceiptValid
  decide +kernel

theorem approx_transport : TransportReceiptValid approxPayload := by
  unfold TransportReceiptValid
  decide +kernel

theorem approx_external (i : Fin 4) : providerExternal approxPayload i := by
  fin_cases i
  · trivial
  · trivial
  · exact approx_original
  · exact approx_approximate

theorem approx_receipts (i : Fin 4) : providerReceiptValid approxPayload i := by
  fin_cases i
  · exact approx_matrix
  · exact approx_survival
  · exact approx_cq1
  · exact approx_transport

theorem approx_property_checked : checkPropertyTables approxPayload approxFineTables = true := by
  decide +kernel

theorem approx_composition_checked :
    checkApproxComposition approxPayload approxData approxCoarseInputs = true := by
  decide +kernel

theorem approx_composed : ComposedApproxQuotientGuarantee approxPayload approxFineTables approxData approxCoarseInputs :=
  approx_quotient_after_pipeline approxPayload approxFineTables approxData approxCoarseInputs
    approx_external approx_receipts approx_property_checked approx_coarse_admissible approx_composition_checked

theorem approx_original_margin_budget :
    |approxGeometry.originalMargin - approxData.coarseOriginalMargin| ≤
      env approxData.defect0 approxSubject.horizon + env approxData.defectJ approxSubject.horizon :=
  approx_composed.2.originalMargin.marginBudget

theorem approx_retained_coarse_lower : (51/200 : ℚ) ≤ approxData.coarseApproximateMargin := by
  have h := approx_composed.2.retainedCoarseLowerBound
  norm_num [approxPayload, approxSubject, sixSubject, approxData, env] at h ⊢

theorem approx_not_exact : checkExactQuotient approxPayload approxGeometry = false := by
  decide +kernel

theorem approx_wrong_treatment_defect :
    checkApproxComposition approxPayload { approxData with defectJ := 0 } approxCoarseInputs = false := by
  decide +kernel

theorem approx_wrong_minimum :
    checkApproxComposition approxPayload { approxData with coarseApproximateMargin := 51/200 } approxCoarseInputs = false := by
  decide +kernel

theorem approx_wrong_comparison :
    checkApproxComposition approxPayload
      { approxData with geometry := { approxGeometry with comparison := {0} } } approxCoarseInputs = false := by
  decide +kernel

theorem approx_wrong_source :
    checkApproxComposition approxPayload approxData
      { approxCoarseInputs with treated := coarseK0 } = false := by
  decide +kernel

theorem approx_wrong_witness :
    checkApproxComposition approxPayload approxData { approxCoarseInputs with secondStart := 0 } = false := by
  decide +kernel

theorem coarse_original_checked :
    checkCQ1 approxGeometry.K0 approxGeometry.K1 approxGeometry.region approxGeometry.basin
      approxGeometry.comparison approxGeometry.propertySet approxSubject.horizon 0
      approxData.coarseOriginalMargin 0 1 = true := by decide +kernel

theorem coarse_approximate_checked :
    checkCQ1 approxGeometry.A0 approxGeometry.A1 approxGeometry.region approxGeometry.basin
      approxGeometry.comparison approxGeometry.propertySet approxSubject.horizon 0
      approxData.coarseApproximateMargin 0 1 = true := by decide +kernel

theorem coarse_original_certificate :
    RealizedPairCQ1 (inducedMatrix coarseK0) (inducedMatrix coarseK1)
      approxGeometry.region approxGeometry.basin approxGeometry.comparison approxGeometry.propertySet
      approxSubject.horizon 0 approxData.coarseOriginalMargin :=
  checked_approx_coarse_original approxPayload approxData approxCoarseInputs approx_composed.2 0 coarse_original_checked

theorem coarse_approximate_certificate :
    RealizedPairCQ1 (inducedMatrix coarseKA0) (inducedMatrix coarseKA1)
      approxGeometry.region approxGeometry.basin approxGeometry.comparison approxGeometry.propertySet
      approxSubject.horizon 0 approxData.coarseApproximateMargin :=
  checked_approx_coarse_approximate approxPayload approxData approxCoarseInputs approx_composed.2 0 coarse_approximate_checked


/-- The nonzero-defect four-role fixture genuinely violates exact
lumpability, not just another field of the exact quotient contract. -/
theorem approx_four_lumpable_rejected : ¬ FourLumpable approxPayload approxGeometry := by
  decide +kernel

/-- Change a physical row that is inactive under the supplied treated alpha.
Every induced-matrix check still passes, but the original typed intervention
is no longer admissible. -/
def wrongCoarseTreatment : FiniteWorldInput 1 3 2 where
  feasible := fun _ _ _ => True
  alpha := coarseK1.alpha
  world := fun _ x a xp =>
    if x = 1 ∧ a = 0 then worldRow x 1 xp else worldRow x a xp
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

def wrongApproxCoarseInputs : CoarseCQ1Inputs 1 3 2 :=
  { approxCoarseInputs with treated := wrongCoarseTreatment }

theorem approx_wrong_label_numeric_gate_pass :
    checkApproxComposition approxPayload approxData wrongApproxCoarseInputs = true := by
  decide +kernel

theorem approx_wrong_label_rejected : ¬ CoarseSourceAdmissible approxPayload wrongApproxCoarseInputs := by
  intro h
  have hp := h.1.1.2 (0 : Fin 1) (1 : Fin 3) (0 : Fin 2) (1 : Fin 3)
  change (1/4 : ℚ) = 1 at hp
  norm_num at hp


/-- Independent finite certificate at the exact attained fine original margin. -/
theorem fine_original_certificate :
    RealizedPairCQ1 (inducedMatrix fine0) (inducedMatrix fine1)
      approxSubject.region approxSubject.basin approxSubject.comparison approxSubject.propertySet
      approxSubject.horizon 0 approxGeometry.originalMargin :=
  checked_realized_pair_cq1 _ _ _ _ _ _ _ _ _ 0 1 (by decide +kernel)

/-- Do not substitute the inherited lower bound for the actual fine margin. -/
theorem fine_approximate_certificate :
    RealizedPairCQ1 (inducedMatrix fineA0) (inducedMatrix fineA1)
      approxSubject.region approxSubject.basin approxSubject.comparison approxSubject.propertySet
      approxSubject.horizon 0 approxGeometry.approximateMargin :=
  checked_realized_pair_cq1 _ _ _ _ _ _ _ _ _ 0 1 (by decide +kernel)

theorem actual_original_margin_correspondence :
    RealizedPairMarginBudget (inducedMatrix fine0) (inducedMatrix fine1)
      (inducedMatrix coarseK0) (inducedMatrix coarseK1)
      approxSubject.region approxSubject.basin approxSubject.comparison approxSubject.propertySet
      approxGeometry.region approxGeometry.basin approxGeometry.comparison approxGeometry.propertySet
      approxSubject.horizon approxGeometry.originalMargin approxData.coarseOriginalMargin
      (env approxData.defect0 approxSubject.horizon + env approxData.defectJ approxSubject.horizon) := by
  apply checked_realized_pair_margin_budget (q := approxGeometry.projection) (η := 0) (ηc := 0)
  · exact fine_original_certificate
  · exact coarse_original_certificate
  · exact approx_composed.2.originalMargin

theorem actual_approximate_margin_correspondence :
    RealizedPairMarginBudget (inducedMatrix fineA0) (inducedMatrix fineA1)
      (inducedMatrix coarseKA0) (inducedMatrix coarseKA1)
      approxSubject.region approxSubject.basin approxSubject.comparison approxSubject.propertySet
      approxGeometry.region approxGeometry.basin approxGeometry.comparison approxGeometry.propertySet
      approxSubject.horizon approxGeometry.approximateMargin approxData.coarseApproximateMargin
      (env approxData.defectA0 approxSubject.horizon + env approxData.defectAJ approxSubject.horizon) := by
  apply checked_realized_pair_margin_budget (q := approxGeometry.projection) (η := 0) (ηc := 0)
  · exact fine_approximate_certificate
  · exact coarse_approximate_certificate
  · exact approx_composed.2.approximateMargin

end PermanssonResearch.Composition.ApproxCompositionFixture
