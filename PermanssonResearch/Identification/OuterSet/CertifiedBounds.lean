import PermanssonResearch.Compatibility.ExternalLPStandardForm

/-! Exact affine bounds over a declared bounded real polytope.

The coefficients and primal/dual certificates are rational. Every competitor
is real-valued. No grid, statistical sampling, data-derived model inclusion, or
nonlinear objective is substituted for the full-domain quantifier.

The application owns the complete normalized constraint matrix and coordinate
translation. A separate compatible model set inherits these bounds only through
an explicit inclusion premise and its own nonemptiness witness.
-/
namespace PermanssonResearch.Identification.OuterSet

open PermanssonResearch.ApplicationBridge.LinearProgramReceipt

set_option autoImplicit false

variable {m n : ℕ}

def RealFeasible (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (z : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ z j) ∧ ∀ i, (∑ j, (A i j : ℝ) * z j) ≤ (b i : ℝ)

def OuterDomain (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (lo hi : Fin n → ℚ) (x : Fin n → ℝ) : Prop :=
  (∀ j, (lo j : ℝ) ≤ x j ∧ x j ≤ (hi j : ℝ)) ∧
    RealFeasible A b (fun j => x j - (lo j : ℝ))

def affineValue (c : Fin n → ℚ) (offset : ℚ) (x : Fin n → ℝ) : ℝ :=
  (offset : ℝ) + ∑ j, (c j : ℝ) * x j

theorem affine_shift (c lo : Fin n → ℚ) (offset : ℚ) (x : Fin n → ℝ) :
    affineValue c offset x =
      ((offset + objective c lo : ℚ) : ℝ) +
        ∑ j, (c j : ℝ) * (x j - (lo j : ℝ)) := by
  unfold affineValue objective
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem rational_member (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (lo hi x : Fin n → ℚ)
    (box : ∀ j, lo j ≤ x j ∧ x j ≤ hi j)
    (feasible : primalFeasible A b (fun j => x j - lo j)) :
    OuterDomain A b lo hi (fun j => (x j : ℝ)) := by
  constructor
  · intro j
    change (lo j : ℝ) ≤ (x j : ℝ) ∧ (x j : ℝ) ≤ (hi j : ℝ)
    constructor
    · exact_mod_cast (box j).1
    · exact_mod_cast (box j).2
  · constructor
    · intro j
      change (0 : ℝ) ≤ (x j : ℝ) - (lo j : ℝ)
      have h : (0 : ℚ) ≤ x j - lo j := feasible.1 j
      exact_mod_cast h
    · intro i
      change (∑ j, (A i j : ℝ) * ((x j : ℝ) - (lo j : ℝ))) ≤ (b i : ℝ)
      have h : (∑ j, A i j * (x j - lo j)) ≤ b i := feasible.2 i
      exact_mod_cast h

/-- Two exact feasible, matching primal/dual certificates establish attained
lower and upper bounds for every real point in the complete declared polytope. -/
theorem certified_outer_bounds
    (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (c lo hi : Fin n → ℚ) (offset : ℚ)
    (lowerPoint upperPoint : Fin n → ℚ)
    (lowerDual upperDual : Fin m → ℚ)
    (lowerBox : ∀ j, lo j ≤ lowerPoint j ∧ lowerPoint j ≤ hi j)
    (upperBox : ∀ j, lo j ≤ upperPoint j ∧ upperPoint j ≤ hi j)
    (lowerFeasible : primalFeasible A b (fun j => lowerPoint j - lo j))
    (upperFeasible : primalFeasible A b (fun j => upperPoint j - lo j))
    (lowerDualFeasible : dualFeasible A (fun j => -c j) lowerDual)
    (upperDualFeasible : dualFeasible A c upperDual)
    (lowerGap : objective (fun j => -c j) (fun j => lowerPoint j - lo j) =
      dualBound b lowerDual)
    (upperGap : objective c (fun j => upperPoint j - lo j) =
      dualBound b upperDual) :
    OuterDomain A b lo hi (fun j => (lowerPoint j : ℝ)) ∧
    OuterDomain A b lo hi (fun j => (upperPoint j : ℝ)) ∧
    ∀ x : Fin n → ℝ, OuterDomain A b lo hi x →
      affineValue c offset (fun j => (lowerPoint j : ℝ)) ≤ affineValue c offset x ∧
      affineValue c offset x ≤ affineValue c offset (fun j => (upperPoint j : ℝ)) := by
  refine ⟨rational_member A b lo hi lowerPoint lowerBox lowerFeasible,
    rational_member A b lo hi upperPoint upperBox upperFeasible, ?_⟩
  intro x hx
  have upperBound := optimum_over_reals A b c (fun j => upperPoint j - lo j)
    upperDual upperFeasible upperDualFeasible upperGap
    (fun j => x j - (lo j : ℝ)) hx.2.1 hx.2.2
  have lowerBound := optimum_over_reals A b (fun j => -c j)
    (fun j => lowerPoint j - lo j) lowerDual lowerFeasible lowerDualFeasible lowerGap
    (fun j => x j - (lo j : ℝ)) hx.2.1 hx.2.2
  simp only [Rat.cast_neg, neg_mul, Finset.sum_neg_distrib] at lowerBound
  rw [affine_shift c lo offset (fun j => (lowerPoint j : ℝ)),
    affine_shift c lo offset x, affine_shift c lo offset (fun j => (upperPoint j : ℝ))]
  have hl : (∑ j, (c j : ℝ) * ((lowerPoint j : ℝ) - (lo j : ℝ))) ≤
      ∑ j, (c j : ℝ) * (x j - (lo j : ℝ)) := by
    simpa only [Rat.cast_sub] using (neg_le_neg_iff.mp lowerBound)
  have hu : (∑ j, (c j : ℝ) * (x j - (lo j : ℝ))) ≤
      ∑ j, (c j : ℝ) * ((upperPoint j : ℝ) - (lo j : ℝ)) := by
    simpa only [Rat.cast_sub] using upperBound
  constructor <;> linarith

/-- Application to a compatible family requires actual set inclusion. Its
nonemptiness does not follow from nonemptiness of the larger outer polytope. -/
theorem transfer_to_compatible_set
    (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (c lo hi : Fin n → ℚ) (offset : ℚ)
    (L U : ℝ) (bounds : ∀ x, OuterDomain A b lo hi x →
      L ≤ affineValue c offset x ∧ affineValue c offset x ≤ U)
    (compatible : Set (Fin n → ℝ)) (witness : Fin n → ℝ)
    (inCompatible : witness ∈ compatible)
    (included : ∀ x ∈ compatible, OuterDomain A b lo hi x) :
    compatible.Nonempty ∧ ∀ x ∈ compatible,
      L ≤ affineValue c offset x ∧ affineValue c offset x ≤ U :=
  ⟨⟨witness, inCompatible⟩, fun x hx => bounds x (included x hx)⟩

end PermanssonResearch.Identification.OuterSet
