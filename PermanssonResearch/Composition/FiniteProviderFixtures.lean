import PermanssonResearch.Composition.FiniteProviderPipeline
import Mathlib.Tactic

/-! Neutral three-state, two-action arithmetic fixture. There are no external
data, policy recommendations, or empirical claims. The actual reflected
source inputs, rational matrices, path-property and transport checks are
used throughout the proof. -/
namespace PermanssonResearch.Composition.ProviderFixture
open PermanssonResearch.Composition
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false

def mixInput (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteWorldInput 1 3 2 where
  feasible := fun _ _ _ => True
  alpha := fun _ _ a => if a = 0 then p else 1-p
  world := fun _ x a xp => if xp = (if a = 0 then x else 2) then 1 else 0
  update := fun _ _ _ _ _ => 1
  alpha_nonneg := by
    intro s x a
    split <;> linarith
  alpha_zero_of_infeasible := by
    intro s x a h
    exact False.elim (h trivial)
  world_nonneg := by
    intro s x a xp
    split_ifs <;> norm_num
  update_nonneg := by intros; norm_num
  alpha_sum_one := by
    intro s x
    simp [Fin.sum_univ_two] <;> ring
  world_sum_one := by
    intro s x a
    fin_cases x <;> fin_cases a <;> norm_num [Fin.sum_univ_three]
  update_sum_one := by
    intros
    simp

def baseInput : FiniteWorldInput 1 3 2 := mixInput 1 (by norm_num) (by norm_num)
def treatedInput : FiniteWorldInput 1 3 2 := mixInput 0 (by norm_num) (by norm_num)
def approxBaseInput : FiniteWorldInput 1 3 2 := mixInput (9/10) (by norm_num) (by norm_num)
def approxTreatedInput : FiniteWorldInput 1 3 2 := mixInput (1/10) (by norm_num) (by norm_num)

def fixtureRegion : Finset (Fin 3) := {0,1}

def fixtureSubject : FiniteProviderSubject 1 3 2 where
  base := baseInput
  treated := treatedInput
  approxBase := approxBaseInput
  approxTreated := approxTreatedInput
  target := .alpha
  region := fixtureRegion
  basin := fixtureRegion
  comparison := fixtureRegion
  propertySet := fixtureRegion
  horizon := 1
  eta := 0
  kappa := 1
  firstStart := 0
  secondStart := 1

def fixtureBaseTable (_t : ℕ) (x : Fin 3) : ℚ :=
  if x ∈ fixtureRegion then 1 else 0

def fixtureTreatedTable (t : ℕ) (x : Fin 3) : ℚ :=
  if t = 0 then fixtureBaseTable t x else 0

def fixturePayload : FiniteProviderPayload 1 3 2 where
  subject := fixtureSubject
  receipt := {
    K0 := inducedMatrix baseInput
    K1 := inducedMatrix treatedInput
    A0 := inducedMatrix approxBaseInput
    A1 := inducedMatrix approxTreatedInput
    baseTable := fixtureBaseTable
    treatedTable := fixtureTreatedTable
    delta0 := 1/10
    deltaJ := 1/10 }

theorem mix_held_fixed (p q : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    HeldFixed (mixInput p hp0 hp1) (mixInput q hq0 hq1) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩

theorem fixture_original : originalAdmissible fixtureSubject := by
  refine ⟨?_, ?_⟩
  · exact mix_held_fixed 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro s x a xp sp
    rfl

theorem fixture_approximate : approximateAdmissible fixtureSubject := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mix_held_fixed 1 (9/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mix_held_fixed 1 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mix_held_fixed (9/10) (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro s x a xp sp
    rfl

theorem fixture_matrix_checks : MatrixChecks fixturePayload := by
  unfold MatrixChecks
  decide +kernel

theorem fixture_survival_checks : SurvivalChecks fixturePayload := by
  unfold SurvivalChecks
  decide +kernel

theorem fixture_cq1_check : CQ1ReceiptValid fixturePayload := by
  unfold CQ1ReceiptValid
  decide +kernel

theorem fixture_transport_check : TransportReceiptValid fixturePayload := by
  unfold TransportReceiptValid
  decide +kernel

theorem fixture_provider_external (i : Fin 4) : providerExternal fixturePayload i := by
  fin_cases i
  · trivial
  · trivial
  · exact fixture_original
  · exact fixture_approximate

theorem fixture_provider_receipts (i : Fin 4) : providerReceiptValid fixturePayload i := by
  fin_cases i
  · exact fixture_matrix_checks
  · exact fixture_survival_checks
  · exact fixture_cq1_check
  · exact fixture_transport_check

theorem fixture_provider_final :
    (SurvivalGuarantee fixturePayload ∧ CQ1Guarantee fixturePayload) ∧
      TransportGuarantee fixturePayload :=
  finite_provider_final fixturePayload fixture_provider_external fixture_provider_receipts

theorem fixture_transport_margin :
    fixtureSubject.kappa - env fixturePayload.receipt.delta0 fixtureSubject.horizon -
      env fixturePayload.receipt.deltaJ fixtureSubject.horizon = (4/5 : ℚ) := by
  decide +kernel

theorem wrong_matrix_check :
    checkMatrixBinding baseInput (inducedMatrix treatedInput) = false := by
  decide +kernel

theorem wrong_property_check :
    checkCQ1 (inducedMatrix baseInput) (inducedMatrix treatedInput)
      fixtureRegion fixtureRegion fixtureRegion {2} 1 0 1 0 1 = false := by
  decide +kernel

theorem wrong_horizon_check :
    checkCQ1 (inducedMatrix baseInput) (inducedMatrix treatedInput)
      fixtureRegion fixtureRegion fixtureRegion fixtureRegion 0 0 1 0 1 = false := by
  decide +kernel

theorem dropped_comparison_check :
    checkCQ1 (inducedMatrix baseInput) (inducedMatrix treatedInput)
      fixtureRegion fixtureRegion {0} fixtureRegion 1 0 1 0 1 = false := by
  decide +kernel

theorem retention_without_certificate :
    checkSurvivalTable (inducedMatrix baseInput) fixtureRegion 1 fixtureBaseTable = true ∧
    checkCQ1 (inducedMatrix baseInput) (inducedMatrix baseInput)
      fixtureRegion fixtureRegion fixtureRegion fixtureRegion 1 0 1 0 1 = false := by
  decide +kernel

theorem false_transport_budget :
    checkTransport (inducedMatrix baseInput) (inducedMatrix treatedInput)
      (inducedMatrix approxBaseInput) (inducedMatrix approxTreatedInput) 1 1 1 1 = false := by
  decide +kernel

theorem wrong_target_rejected : ¬ sourcePairAdmissible .update baseInput treatedInput := by
  intro h
  have he := h.2 (0 : Fin 1) (0 : Fin 3) (0 : Fin 2)
  norm_num [baseInput,treatedInput,mixInput] at he

end PermanssonResearch.Composition.ProviderFixture
