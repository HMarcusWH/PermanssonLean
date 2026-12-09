import PermanssonResearch.ContinuousTime.ClockPathLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

namespace PermanssonResearch.ContinuousTime.ArrivalClock

instance : MeasurableSpace ArrivalClock := MeasurableSpace.comap arrival inferInstance

theorem measurable_arrival : Measurable arrival := Measurable.of_comap_le le_rfl

theorem measurable_count : Measurable (fun p : ArrivalClock × ℝ => p.1.count p.2) := by
  apply measurable_find (fun p : ArrivalClock × ℝ => p.1.unbounded p.2)
  intro k
  exact measurableSet_lt measurable_snd (((measurable_pi_apply k).comp measurable_arrival).comp measurable_fst)

/-- Joint time, clock and state-sequence evaluation. Measurability includes a
    tick exactly at the query time, according to the right-continuous choice. -/
theorem measurable_eval {Y : Type*} [MeasurableSpace Y] :
    Measurable (fun p : (ArrivalClock × ℝ) × (ℕ → Y) => p.1.1.eval p.2 p.1.2) := by
  have he : Measurable (fun q : (ℕ → Y) × ℕ => q.1 q.2) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply k
  exact he.comp (measurable_snd.prodMk (measurable_count.comp measurable_fst))

end PermanssonResearch.ContinuousTime.ArrivalClock
