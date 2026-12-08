import PermanssonResearch.Compatibility.CountFixture
import PermanssonResearch.Compatibility.FFBBPFiniteLaw

/-! Receiving-world interpretation of the selected two-label count fixture.
The second stochastic channel acts on the output of the first one. -/
namespace PermanssonResearch.Compatibility.SelectedCounts

open PermanssonResearch.ActionTrace
open PermanssonResearch.Compatibility.FiniteLaw

open PermanssonResearch.Compatibility.CountFixture

noncomputable def mix₁ : Row Bool :=
  (row inputs (by decide)).bind fun a => row (firstRows a) (by cases a <;> decide)
noncomputable def mix₂ : Row Bool :=
  mix₁.bind fun a => row (secondRows a) (by cases a <;> decide)

/-- Repeated labels and an explicit zero-weight atom are retained in the raw input. -/
theorem selected [MeasurableSpace Bool] [MeasurableSingletonClass Bool] :
    (row inputs (by decide)).mass true = 1 / 2 ∧
    (row (inputs.filter (fun x => x.1)) (by decide)).mass true = 1 ∧
    total (inputs.filter (fun _ => false)) = 0 ∧
    mix₁.mass true = 5 / 8 ∧ mix₂.mass true = 13 / 24 ∧
    PermanssonLean.ProbabilitySupport.eventTotalVariation
      (row inputs (by decide)).measure (row comparison (by decide)).measure = 1 / 4 := by
  rw [eventTV_halfL1]
  norm_num [mix₁, mix₂, Row.bind, row, total, atomCount, firstRows, secondRows,
    inputs, comparison, Fintype.sum_bool, abs_of_nonneg, abs_of_nonpos]

end PermanssonResearch.Compatibility.SelectedCounts
