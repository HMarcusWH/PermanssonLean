import PermanssonResearch.Composition.PipelineSoundness
import PermanssonResearch.Composition.ErrorBudgetComposition

/-! Neutral three-node arithmetic pipeline. Two checked distance bounds
imply a third bound by the triangle theorem. -/
namespace PermanssonResearch.Composition.Fixture
open PermanssonResearch.Composition
set_option autoImplicit false
noncomputable section

def absoluteBoundContract : CapabilityContract (ℝ × ℝ) ℝ Unit ℝ where
  premise := fun _ e => 0 ≤ e
  guarantee := fun s e _ => |s.1-s.2| ≤ e
  accepts := fun s e _ r => r = |s.1-s.2| ∧ r ≤ e
  sound := by
    intro s e o r ha hr
    rw [← hr.1]
    exact hr.2

def boundJudgement (x y b : ℝ) : Judgement (ℝ × ℝ) :=
  ⟨(x,y), fun s => |s.1-s.2| ≤ b⟩

def fixtureConclusion (i : Fin 3) : Judgement (ℝ × ℝ) :=
  if i = 0 then boundJudgement 0 (3/2) 2
  else if i = 1 then boundJudgement (3/2) 3 3
  else boundJudgement 0 3 5

def fixtureParents (i : Fin 3) : Finset (Fin 3) :=
  if i = 2 then {0,1} else ∅

theorem fixture_earlier : ∀ i j : Fin 3, j ∈ fixtureParents i → j.val < i.val := by
  decide

def fixtureExternal (i : Fin 3) : Prop :=
  if i = 0 then 0 ≤ (2 : ℝ) else if i = 1 then 0 ≤ (3 : ℝ) else True

def fixtureReceipt (i : Fin 3) : Prop :=
  if i = 0 then absoluteBoundContract.accepts (0,3/2) 2 () (3/2)
  else if i = 1 then absoluteBoundContract.accepts (3/2,3) 3 () (3/2)
  else True

def fixturePipeline : Pipeline (ℝ × ℝ) 3 where
  conclusions := fixtureConclusion
  parents := fixtureParents
  earlier := fixture_earlier
  required := fun _ j => fixtureConclusion j
  bridges := fun _ j _ => identity_transport (fixtureConclusion j)
  external := fixtureExternal
  receiptValid := fixtureReceipt
  localSound := by
    intro i ha hr hp
    fin_cases i
    · change 0 ≤ (2 : ℝ) at ha
      change absoluteBoundContract.accepts (0,3/2) 2 () (3/2) at hr
      change |(0 : ℝ)-3/2| ≤ 2
      exact checkedGuarantee absoluteBoundContract (0,3/2) 2 () (3/2) ha hr
    · change 0 ≤ (3 : ℝ) at ha
      change absoluteBoundContract.accepts (3/2,3) 3 () (3/2) at hr
      change |(3/2 : ℝ)-3| ≤ 3
      exact checkedGuarantee absoluteBoundContract (3/2,3) 3 () (3/2) ha hr
    · have h0 := hp 0 (by decide)
      have h1 := hp 1 (by decide)
      change |(0 : ℝ)-3/2| ≤ 2 at h0
      change |(3/2 : ℝ)-3| ≤ 3 at h1
      change |(0 : ℝ)-3| ≤ 5
      calc
        |(0 : ℝ)-3| ≤ 2+3 := abs_budget_add h0 h1
        _ = 5 := by norm_num

theorem fixture_external (i : Fin 3) : fixtureExternal i := by
  fin_cases i <;> norm_num [fixtureExternal]

theorem fixture_receipts (i : Fin 3) : fixtureReceipt i := by
  fin_cases i <;> norm_num [fixtureReceipt,absoluteBoundContract]

theorem fixture_sound : ∀ i, (fixturePipeline.conclusions i).Holds :=
  pipeline_sound fixturePipeline fixture_external fixture_receipts

theorem fixture_final : |(0 : ℝ)-3| ≤ 5 := fixture_sound 2

theorem wrong_bound_rejected : ¬ (|(0 : ℝ)-3| ≤ 1) := by norm_num

theorem wrong_subject_rejected :
    ¬ ExactLink (boundJudgement 0 (3/2) 2) (boundJudgement 0 3 2) := by
  intro h
  have he := congrArg Prod.snd h.sameSubject
  norm_num [boundJudgement] at he

theorem self_edge_rejected : (2 : Fin 3) ∉ fixturePipeline.parents 2 :=
  pipeline_no_self_dependency fixturePipeline 2

def conditionalContract : CapabilityContract Unit Unit Unit Unit where
  premise := fun _ _ => False
  guarantee := fun _ _ _ => False
  accepts := fun _ _ _ _ => True
  sound := fun _ _ _ _ h _ => h

theorem conditional_receipt_valid : conditionalContract.accepts () () () () := trivial

theorem missing_premise_rejected : ¬ conditionalContract.guarantee () () () := not_false

theorem unnormalized_clamp_rejected : ¬ (|(0 : ℝ)-3| ≤ min 1 (2+3)) := by
  norm_num

end
end PermanssonResearch.Composition.Fixture
