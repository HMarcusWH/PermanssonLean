import PermanssonResearch.Compatibility.FFBBPFiniteLaw

/-! Versioned receiving consequences of the existing finite-law bridge.
The original raw list is retained as data. Cross-multiplied complete atom
counts identify the represented probability measure, not the original list.
Killing keeps lost mass; it is not conditioning or a probability-row coercion.
No source declaration from a foreign Lean environment is imported here. -/

namespace PermanssonResearch.Compatibility.FiniteLawV2

open PermanssonResearch.ActionTrace
open PermanssonResearch.Compatibility.FiniteLaw
open scoped BigOperators

variable {α : Type} [Fintype α] [DecidableEq α]

theorem represented_measure_agreement [MeasurableSpace α]
    (xs ys : List (α × ℕ)) (hx : 0 < total xs) (hy : 0 < total ys)
    (agree : ∀ a, atomCount xs a * total ys = atomCount ys a * total xs) :
    (row xs hx).measure = (row ys hy).measure := by
  simp only [Row.measure]
  apply Finset.sum_congr rfl
  intro a _
  rw [ratio_agreement xs ys hx hy agree a]

/-- With the complete singleton event algebra, equality of represented
probability measures is exactly equality of all normalized raw atom counts.
It does not identify the original list, its scale, or its duplicate layout.
The singleton measurability premise is essential for the reverse direction.
-/
theorem represented_measure_iff_ratios [MeasurableSpace α] [MeasurableSingletonClass α]
    (xs ys : List (α × ℕ)) (hx : 0 < total xs) (hy : 0 < total ys) :
    (row xs hx).measure = (row ys hy).measure ↔
      ∀ a, atomCount xs a * total ys = atomCount ys a * total xs := by
  constructor
  · intro same a
    have atom := congrArg (fun μ : MeasureTheory.Measure α => μ {a}) same
    rw [Row.measure_singleton, Row.measure_singleton] at atom
    have mass := congrArg ENNReal.toReal atom
    rw [ENNReal.toReal_ofReal ((row xs hx).nonneg a),
      ENNReal.toReal_ofReal ((row ys hy).nonneg a)] at mass
    change (atomCount xs a : ℝ) / (total xs : ℝ) =
      (atomCount ys a : ℝ) / (total ys : ℝ) at mass
    have products := (div_eq_div_iff
      (by exact_mod_cast hx.ne' : (total xs : ℝ) ≠ 0)
      (by exact_mod_cast hy.ne' : (total ys : ℝ) ≠ 0)).mp mass
    exact_mod_cast products
  · exact represented_measure_agreement xs ys hx hy

def killedMass (p : Row α) (event : α → Bool) (a : α) : ℝ :=
  if event a then p.mass a else 0

theorem killedMass_nonnegative (p : Row α) (event : α → Bool) (a : α) :
    0 ≤ killedMass p event a := by
  unfold killedMass
  split
  · exact p.nonneg a
  · exact le_rfl

theorem killed_total_le_one (p : Row α) (event : α → Bool) :
    (∑ a, killedMass p event a) ≤ 1 := by
  calc
    (∑ a, killedMass p event a) ≤ ∑ a, p.mass a := by
      apply Finset.sum_le_sum
      intro a _
      unfold killedMass
      split
      · exact le_rfl
      · exact p.nonneg a
    _ = 1 := p.total

theorem killed_total_is_event_mass (p : Row α) (event : α → Bool) :
    (∑ a, killedMass p event a) = ∑ a, if event a then p.mass a else 0 := rfl

theorem killed_zero_atom (p : Row α) (event : α → Bool) (a : α)
    (excluded : event a = false) : killedMass p event a = 0 := by
  simp [killedMass, excluded]

end PermanssonResearch.Compatibility.FiniteLawV2
