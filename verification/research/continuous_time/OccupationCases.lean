import PermanssonResearch.ContinuousTime.FiniteCalendarRegime
import PermanssonResearch.ContinuousTime.TimeOccupationCountermodels

open MeasureTheory ProbabilityTheory Set PermanssonResearch.ContinuousTime

-- A common clock preserves the elapsed occupation of a quotient property, through
-- times lying strictly inside a holding interval as well as right at an arrival.
example (c : ArrivalClock) (z : ℕ → Bool × Bool) (t : ℝ) (f : Bool → ℝ) :
    c.elapsedScore z (f ∘ Prod.fst) t = c.elapsedScore (Prod.fst ∘ z) f t := quotient_elapsed Prod.fst c z f t
-- A visible state can agree while states with different action marks remain distinguishable.
example : (true,false).1 = (true,true).1 ∧ (true,false) ≠ (true,true) := by decide

#print axioms PermanssonResearch.ContinuousTime.stationary_iff_balance
#print axioms PermanssonResearch.ContinuousTime.ArrivalClock.elapsed_after_entry
#print axioms PermanssonResearch.ContinuousTime.ArrivalClock.elapsed_of_completed
#print axioms PermanssonResearch.ContinuousTime.calendar_selected_class
#print axioms PermanssonResearch.ContinuousTime.canonical_calendar_occupation
#print axioms PermanssonResearch.ContinuousTime.expected_canonical_calendar
#print axioms PermanssonResearch.ContinuousTime.TimeOccupationCountermodels.refresh_calendar
#print axioms PermanssonResearch.ContinuousTime.TimeOccupationCountermodels.periodic_calendar
#print axioms PermanssonResearch.ContinuousTime.TimeOccupationCountermodels.absorbing_mixture
#print axioms PermanssonResearch.ContinuousTime.quotient_path_law
#print axioms PermanssonResearch.ContinuousTime.exact_calendar_of_eventual_descriptor
#print axioms PermanssonResearch.ContinuousTime.exact_calendar_retains
#print axioms PermanssonResearch.ContinuousTime.exact_calendar_of_class_targets
#print axioms PermanssonResearch.ContinuousTime.calendar_PR_iff
