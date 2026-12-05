import PermanssonResearch.Composition.QuotientPropertyTransport
import Mathlib.Tactic

/-! Six-state neutral static instance. Keep the existing emitted 1..2
coordinate cap; this separately proves a 2×3 typed source construction. -/
namespace PermanssonResearch.Composition.QuotientFixture

open PermanssonResearch.Composition
open PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.ControlTableReceipt
open PermanssonResearch.ApplicationBridge.MenuReceipt
open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt
open PermanssonResearch.ReverseSolver
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def worldRow (x : Fin 3) (a : Fin 2) (xp : Fin 3) : ℚ :=
  if a = 0 then (if xp = x then 1 else 0)
  else if x = 1 then (if xp = 1 then 1/4 else if xp = 2 then 3/4 else 0)
  else if xp = 2 then 1 else 0

def mixSix (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FiniteWorldInput 2 3 2 where
  feasible := fun _ _ _ => True
  alpha := fun _ _ a => if a = 0 then p else 1-p
  world := fun _ x a xp => worldRow x a xp
  update := fun s _ _ _ sp => if sp = s then 1 else 0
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
  update_nonneg := by
    intro s x a xp sp
    split <;> norm_num
  alpha_sum_one := by
    intro s x
    simp [Fin.sum_univ_two] <;> ring
  world_sum_one := by
    intro s x a
    fin_cases x <;> fin_cases a <;> norm_num [worldRow, Fin.sum_univ_three]
  update_sum_one := by
    intro s x a xp
    fin_cases s <;> norm_num [Fin.sum_univ_two]

def source0 := mixSix 1 (by norm_num) (by norm_num)
def source1 := mixSix 0 (by norm_num) (by norm_num)
def sourceA0 := mixSix (9/10) (by norm_num) (by norm_num)
def sourceA1 := source1

def sixQ : Finset (Fin 6) := {0,1,3,4}

def sixSubject : FiniteProviderSubject 2 3 2 where
  base := source0
  treated := source1
  approxBase := sourceA0
  approxTreated := sourceA1
  target := .alpha
  region := Finset.univ
  basin := sixQ
  comparison := sixQ
  propertySet := sixQ
  horizon := 2
  eta := 0
  kappa := 15/16
  firstStart := 0
  secondStart := 1

def sixPayload : FiniteProviderPayload 2 3 2 where
  subject := sixSubject
  receipt := {
    K0 := inducedMatrix source0
    K1 := inducedMatrix source1
    A0 := inducedMatrix sourceA0
    A1 := inducedMatrix sourceA1
    baseTable := fun _ _ => 1
    treatedTable := fun _ _ => 1
    delta0 := 1/10
    deltaJ := 0 }

def coarse0 : RationalMarkovMatrix 3 where
  entry := fun i j => if i = j then 1 else 0
  entry_nonneg := by decide +kernel
  row_sum_one := by decide +kernel

def coarse1 : RationalMarkovMatrix 3 where
  entry := fun i j => worldRow i 1 j
  entry_nonneg := by decide +kernel
  row_sum_one := by decide +kernel

def coarseA0 : RationalMarkovMatrix 3 where
  entry := fun i j => (9/10 : ℚ) * coarse0.entry i j + (1/10 : ℚ) * coarse1.entry i j
  entry_nonneg := by decide +kernel
  row_sum_one := by decide +kernel

def cQ0 (_t : ℕ) (y : Fin 3) : ℚ := if y = 2 then 0 else 1
def cQ1 (t : ℕ) (y : Fin 3) : ℚ :=
  if t = 0 then cQ0 t y else if y = 1 then (if t = 1 then 1/4 else 1/16) else 0
def cQA0 (t : ℕ) (y : Fin 3) : ℚ :=
  if t = 0 then cQ0 t y
  else if y = 0 then (if t = 1 then 9/10 else 81/100)
  else if y = 1 then (if t = 1 then 37/40 else 1369/1600) else 0

def sixQuotient : ExactQuotientData 2 3 1 3 where
  strategicMap := fun _ => 0
  worldMap := id
  K0 := coarse0
  K1 := coarse1
  A0 := coarseA0
  A1 := coarse1
  region := Finset.univ
  basin := {0,1}
  comparison := {0,1}
  propertySet := {0,1}
  regionTables := {
    originalBase := fun _ _ => 1
    originalTreated := fun _ _ => 1
    approximateBase := fun _ _ => 1
    approximateTreated := fun _ _ => 1 }
  propertyTables := {
    originalBase := cQ0
    originalTreated := cQ1
    approximateBase := cQA0
    approximateTreated := cQ1 }
  originalMargin := 15/16
  approximateMargin := 1269/1600

def sixPropertyTables : PrefixBudgetTables 6 where
  originalBase := fun t y => cQ0 t (sixQuotient.projection y)
  originalTreated := fun t y => cQ1 t (sixQuotient.projection y)
  approximateBase := fun t y => cQA0 t (sixQuotient.projection y)
  approximateTreated := fun t y => cQ1 t (sixQuotient.projection y)

theorem heldSix (p q : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : HeldFixed (mixSix p hp0 hp1) (mixSix q hq0 hq1) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ _ _ => rfl⟩

theorem six_original : originalAdmissible sixSubject := by
  refine ⟨?_, ?_⟩
  · exact heldSix 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro s x a xp sp
    rfl

theorem six_approximate : approximateAdmissible sixSubject := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact heldSix 1 (9/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact heldSix 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact heldSix (9/10) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro s x a xp sp
    rfl

theorem six_matrix : MatrixChecks sixPayload := by
  unfold MatrixChecks
  decide +kernel

theorem six_survival : SurvivalChecks sixPayload := by
  unfold SurvivalChecks
  decide +kernel

theorem six_cq1 : CQ1ReceiptValid sixPayload := by
  unfold CQ1ReceiptValid
  decide +kernel

theorem six_transport : TransportReceiptValid sixPayload := by
  unfold TransportReceiptValid
  decide +kernel

theorem six_external (i : Fin 4) : providerExternal sixPayload i := by
  fin_cases i
  · trivial
  · trivial
  · exact six_original
  · exact six_approximate

theorem six_receipts (i : Fin 4) : providerReceiptValid sixPayload i := by
  fin_cases i
  · exact six_matrix
  · exact six_survival
  · exact six_cq1
  · exact six_transport

theorem six_property_checked : checkPropertyTables sixPayload sixPropertyTables = true := by
  decide +kernel

theorem six_quotient_checked : checkExactQuotient sixPayload sixQuotient = true := by
  decide +kernel

theorem six_composed : ComposedR4Guarantee sixPayload sixPropertyTables sixQuotient :=
  quotient_after_pipeline sixPayload sixPropertyTables sixQuotient six_external six_receipts
    six_property_checked six_quotient_checked

theorem six_original_effects :
    finiteEffect coarse0 coarse1 {0,1} 2 0 = 1 ∧
    finiteEffect coarse0 coarse1 {0,1} 2 1 = 15/16 := by
  decide +kernel

theorem six_approximate_effects :
    finiteEffect coarseA0 coarse1 {0,1} 2 0 = 81/100 ∧
    finiteEffect coarseA0 coarse1 {0,1} 2 1 = 1269/1600 := by
  decide +kernel

theorem six_dropped_minimum_rejected :
    checkExactQuotient sixPayload { sixQuotient with comparison := {0} } = false := by
  decide +kernel

end PermanssonResearch.Composition.QuotientFixture
