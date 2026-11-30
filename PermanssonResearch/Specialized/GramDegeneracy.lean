import PermanssonResearch.Specialized.GramSeparation

/-! E-05: exact degenerate boundary of the existing Gram witness.
These statements concern the declared witness, not every direction of an
arbitrary signed operator or an identified empirical feature.
-/

namespace PermanssonResearch.Specialized

open scoped InnerProductSpace
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gramWitness_eq_zero_of_gap_zero {x y : E}
    (hgap : gramGap x y = 0) : gramWitness x y = 0 := by
  have h := norm_gramWitness_sq x y
  rw [hgap, mul_zero] at h
  exact norm_eq_zero.mp ((sq_eq_zero_iff).mp h)

theorem signedGram_zero_of_gap_zero (c : ℝ) (x y : E)
    (hgap : gramGap x y = 0) :
    c * (⟪x, gramWitness x y⟫_ℝ ^ 2 - ⟪y, gramWitness x y⟫_ℝ ^ 2) = 0 := by
  rw [signedGram_witness_value, hgap]
  ring

/-- The existing normalized construction is totalized, and is zero here. -/
theorem unitGramWitness_eq_zero_of_gap_zero {x y : E}
    (hgap : gramGap x y = 0) : unitGramWitness x y = 0 := by
  simp [unitGramWitness, gramWitness_eq_zero_of_gap_zero hgap]

theorem unitWitness_not_unit_of_gap_zero {x y : E}
    (hgap : gramGap x y = 0) : ‖unitGramWitness x y‖ ≠ 1 := by
  simp [unitGramWitness_eq_zero_of_gap_zero hgap]

/-- Necessity does not even require positivity of c; sufficiency does. -/
theorem strict_negative_requires_gap (c : ℝ) (x y : E)
    (hgap : 0 ≤ gramGap x y)
    (hneg : c * (⟪x, gramWitness x y⟫_ℝ ^ 2 -
      ⟪y, gramWitness x y⟫_ℝ ^ 2) < 0) : 0 < gramGap x y := by
  by_contra hn
  have hz : gramGap x y = 0 := le_antisymm (not_lt.mp hn) hgap
  have he := signedGram_zero_of_gap_zero c x y hz
  linarith

theorem signedGram_witness_negative_iff_gap_pos {c : ℝ} (hc : 0 < c)
    (x y : E) (hgap : 0 ≤ gramGap x y) :
    (c * (⟪x, gramWitness x y⟫_ℝ ^ 2 -
      ⟪y, gramWitness x y⟫_ℝ ^ 2) < 0) ↔ 0 < gramGap x y := by
  constructor
  · exact strict_negative_requires_gap c x y hgap
  · exact signedGram_witness_negative hc x y

end PermanssonResearch.Specialized
