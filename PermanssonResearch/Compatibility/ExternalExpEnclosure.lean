import PermanssonResearch.ContinuousTime.IntervalBounds

/-! Receiving scalar semantics for the selected validated-real exponential.

Theorems here justify the mathematical brackets checked by
`federation/exp_enclosure_v2.py`. They do not assert execution/refinement of the
Rust implementation, its parser, or its checked-integer overflow behavior.
No Poisson process or path-property claim is made by this scalar interface.
-/

namespace PermanssonResearch.Compatibility.ExternalExpEnclosure

open PermanssonResearch.ContinuousTime

noncomputable def taylorPartial (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), coefficient x k

noncomputable def taylorUpper (x : ℝ) (N : ℕ) : ℝ :=
  taylorPartial x N + coefficient x (N + 1) / (1 - x / (N + 2))

/-- The constant term guarantees a positive denominator for reciprocal bounds. -/
theorem partial_ge_one {x : ℝ} (hx : 0 ≤ x) (N : ℕ) : 1 ≤ taylorPartial x N := by
  have h := Finset.single_le_sum (fun k _ => coefficient_nonneg hx k)
    (Finset.mem_range.mpr (Nat.zero_lt_succ N))
  simpa [taylorPartial, coefficient] using h

/-- Exact Taylor bracket with the first omitted coefficient at N+1. -/
theorem positive_bracket {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (h : x < N + 2) :
    taylorPartial x N ≤ Real.exp x ∧ Real.exp x ≤ taylorUpper x N := by
  simpa [taylorPartial, taylorUpper] using scalar_exp_bracket hx N h

/-- Negative arguments reverse reciprocal endpoints; positivity is proved. -/
theorem negative_bracket {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (h : x < N + 2) :
    1 / taylorUpper x N ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 1 / taylorPartial x N := by
  obtain ⟨lo, hi⟩ := positive_bracket hx N h
  have hp : 0 < taylorPartial x N := lt_of_lt_of_le zero_lt_one (partial_ge_one hx N)
  rw [Real.exp_neg, ← one_div]
  exact ⟨one_div_le_one_div_of_le (Real.exp_pos x) hi,
    one_div_le_one_div_of_le hp lo⟩

/-- The provider's zero branch has no truncation error. -/
theorem zero_exact : Real.exp (0 : ℝ) = 1 := Real.exp_zero

/-- The coarse negative branch has a valid zero lower bound, never a positive one. -/
theorem coarse_negative_bracket {x : ℝ} (hx : x ≤ -127) :
    0 ≤ Real.exp x ∧ Real.exp x ≤ 1 / (2 : ℝ) ^ 126 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ 126 ≤ Real.exp (126 : ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 126
    simpa only [← Real.exp_nat_mul, mul_one, Nat.cast_ofNat] using h
  have hi : Real.exp (-126 : ℝ) ≤ 1 / (2 : ℝ) ^ 126 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hpow
  exact ⟨(Real.exp_pos x).le, (Real.exp_le_exp.mpr (by linarith)).trans hi⟩

/-- Endpoint brackets enclose every input in the entire supplied interval. -/
theorem interval_bracket {a b x lo hi : ℝ}
    (ha : a ≤ x) (hb : x ≤ b)
    (hlo : lo ≤ Real.exp a) (hhi : Real.exp b ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi :=
  ⟨hlo.trans (Real.exp_le_exp.mpr ha), (Real.exp_le_exp.mpr hb).trans hhi⟩

/-- Strict acceptance uses the directed lower endpoint, including equality cases. -/
theorem strict_lower {x lo threshold : ℝ} (h : lo ≤ Real.exp x)
    (decision : threshold < lo) : threshold < Real.exp x := decision.trans_le h

/-- Strict rejection uses the directed upper endpoint. -/
theorem strict_upper {x hi threshold : ℝ} (h : Real.exp x ≤ hi)
    (decision : hi < threshold) : Real.exp x < threshold := h.trans_lt decision

/-- A zero lower endpoint cannot meet the positive-lower-endpoint predicate. -/
theorem coarse_lower_not_strict : ¬ (0 : ℝ) < 0 := lt_irrefl 0

end PermanssonResearch.Compatibility.ExternalExpEnclosure
