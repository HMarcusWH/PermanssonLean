import PermanssonResearch.ContinuousTime.UniformizedSemigroup
import PermanssonResearch.ContinuousTime.IntervalBounds

namespace PermanssonResearch.ContinuousTime

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def expectation (p : ι → ℝ) (K : Matrix ι ι ℝ) (g : ι → ℝ) : ℝ :=
  ∑ i, p i * ∑ j, K i j * g j

theorem expectation_series (p : ι → ℝ) (K : Matrix ι ι ℝ) (g : ι → ℝ) (x : ℝ) :
    HasSum (fun n => weight x n * expectation p (K^n) g) (expectation p (transition K x) g) := by
  have H := hasSum_sum (s := Finset.univ) fun i _ =>
    (hasSum_sum (s := Finset.univ) fun j _ => (entry_series K x i j).mul_right (g j)).mul_left (p i)
  simpa only [expectation, Finset.mul_sum, mul_assoc, mul_left_comm] using H

omit [DecidableEq ι] in
theorem expectation_bounds {p g : ι → ℝ} {K : Matrix ι ι ℝ} (hK : Stochastic K)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {a b : ℝ} (ha : ∀ i, a ≤ g i) (hb : ∀ i, g i ≤ b) :
    a ≤ expectation p K g ∧ expectation p K g ≤ b := by
  have hconst (c : ℝ) : expectation p K (fun _ => c) = c := by
    simp [expectation, ← Finset.sum_mul, hK.row, hp1]
  have hmono (f h : ι → ℝ) (hle : ∀ i, f i ≤ h i) :
      expectation p K f ≤ expectation p K h := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hle j) (hK.nonneg i j)) (hp i)
  exact ⟨(hconst a).symm.le.trans (hmono _ _ ha), (hmono _ _ hb).trans (hconst b).le⟩

noncomputable def expPartial (x : ℝ) (N : ℕ) := ∑ k ∈ Finset.range (N+1), coefficient x k
noncomputable def expTail (x : ℝ) (N : ℕ) := coefficient x (N+1) / (1-x/(N+2))
noncomputable def expLower (x : ℝ) (N : ℕ) := (expPartial x N + expTail x N)⁻¹
noncomputable def expUpper (x : ℝ) (N : ℕ) := (expPartial x N)⁻¹

theorem inverse_exp_bounds {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (h : x < N+2) :
    expLower x N ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ expUpper x N := by
  have H := scalar_exp_bracket hx N h
  have hp : 0 < expPartial x N := by
    apply Finset.sum_pos'
    · exact fun _ _ => coefficient_nonneg hx _
    · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos N), by simp [coefficient]⟩
  rw [Real.exp_neg]
  exact ⟨inv_anti₀ (Real.exp_pos _) H.2, inv_anti₀ hp H.1⟩

/-- Count tail, with both probability normalization and the complete geometric
    remainder; this is the exact majorant used by the rational receipt. -/
theorem poisson_tail_bound {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (h : x < N+2) :
    ∑' k, weight x (k+(N+1)) ≤ min 1 (expUpper x N * expTail x N) := by
  have hs := poissonWeights_sum x
  have split := hs.summable.sum_add_tsum_nat_add (N+1)
  rw [hs.tsum_eq] at split
  apply le_min
  · have := Finset.sum_nonneg (s := Finset.range (N+1)) fun k _ => weight_nonneg hx k
    linarith
  · have hh : HasSum (coefficient x) (Real.exp x) := by
      unfold coefficient
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
    have hc := hh.summable.sum_add_tsum_nat_add (N+1)
    rw [hh.tsum_eq] at hc
    have ht : ∑' k, coefficient x (k+(N+1)) ≤ expTail x N := by
      have hb := (scalar_exp_bracket hx N h).2
      unfold expTail; linarith
    have hn : 0 ≤ expTail x N := (tsum_nonneg fun k => coefficient_nonneg hx (k+(N+1))).trans ht
    change (∑' k, Real.exp (-x) * coefficient x (k+(N+1))) ≤ _
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (inverse_exp_bounds hx N h).2 hn)

noncomputable def scorePartial (x : ℝ) (N : ℕ) (p : ι → ℝ) (K : Matrix ι ι ℝ) (g : ι → ℝ) :=
  ∑ k ∈ Finset.range (N+1), coefficient x k * expectation p (K^k) g

/-- Bound the omitted weighted score with lower and upper score limits.
    Normalized nonnegative and signed receipts use (0,B) and (-B,B). -/
theorem score_tail_bounds {x a b : ℝ} (hx : 0 ≤ x) (ha : a ≤ 0) (hb : 0 ≤ b)
    (N : ℕ) (h : x < N+2) (p : ι → ℝ) (K : Matrix ι ι ℝ) (g : ι → ℝ)
    (bounds : ∀ n : ℕ, a ≤ expectation p (K^n) g ∧ expectation p (K^n) g ≤ b) :
    let tail := min 1 (expUpper x N * expTail x N)
    let residual := expectation p (transition K x) g - Real.exp (-x) * scorePartial x N p K g
    a * tail ≤ residual ∧ residual ≤ b * tail := by
  dsimp only
  have hs := expectation_series p K g x
  have split := hs.summable.sum_add_tsum_nat_add (N+1)
  rw [hs.tsum_eq] at split
  have head : ∑ k ∈ Finset.range (N+1), weight x k * expectation p (K^k) g =
      Real.exp (-x) * scorePartial x N p K g := by
    simp [weight, coefficient, scorePartial, Finset.mul_sum, mul_assoc]
  rw [head] at split
  have hs' := ((summable_nat_add_iff (N+1)).mpr hs.summable).hasSum
  have hw := ((summable_nat_add_iff (N+1)).mpr (poissonWeights_sum x).summable).hasSum
  have lo := hasSum_le (fun k => mul_le_mul_of_nonneg_right (bounds (k+(N+1))).1
    (weight_nonneg hx _)) (hw.mul_left a) (by simpa only [mul_comm] using hs')
  have hi := hasSum_le (fun k => mul_le_mul_of_nonneg_right (bounds (k+(N+1))).2
    (weight_nonneg hx _)) (by simpa only [mul_comm] using hs') (hw.mul_left b)
  simp_rw [mul_comm (expectation p _ g) (weight x _)] at lo hi
  have tail := poisson_tail_bound hx N h
  constructor
  · linarith [mul_le_mul_of_nonpos_left tail ha]
  · linarith [mul_le_mul_of_nonneg_left tail hb]


/-- Receiving theorem for a bounded signed or normalized finite-state endpoint.
    Every numerical comparison concerns finite sums of input rationals. -/
theorem finite_score_enclosure {x a b lo hi : ℝ} (hx : 0 ≤ x) (ha : a ≤ 0) (hb : 0 ≤ b)
    (N : ℕ) (h : x < N+2) (p : ι → ℝ) (K : Matrix ι ι ℝ) (g : ι → ℝ)
    (hK : Stochastic K) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hga : ∀ i, a ≤ g i) (hgb : ∀ i, g i ≤ b)
    (hlo : lo ≤ max a (min (expLower x N * scorePartial x N p K g)
      (expUpper x N * scorePartial x N p K g) + a * min 1 (expUpper x N * expTail x N)))
    (hhi : min b (max (expLower x N * scorePartial x N p K g)
      (expUpper x N * scorePartial x N p K g) + b * min 1 (expUpper x N * expTail x N)) ≤ hi) :
    lo ≤ expectation p (transition K x) g ∧ expectation p (transition K x) g ≤ hi := by
  have B := expectation_bounds (poissonized_stochastic hK hx) hp hp1 hga hgb
  have rem := score_tail_bounds hx ha hb N h p K g
    (fun n => expectation_bounds (hK.pow n) hp hp1 hga hgb)
  have e := inverse_exp_bounds hx N h
  let S := scorePartial x N p K g
  have prod : min (expLower x N*S) (expUpper x N*S) ≤ Real.exp (-x)*S ∧
      Real.exp (-x)*S ≤ max (expLower x N*S) (expUpper x N*S) := by
    rcases le_total 0 S with hs | hs
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right e.1 hs),
        (mul_le_mul_of_nonneg_right e.2 hs).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right e.2 hs),
        (mul_le_mul_of_nonpos_right e.1 hs).trans (le_max_left _ _)⟩
  dsimp only [S] at prod
  exact ⟨hlo.trans (max_le B.1 (by linarith [prod.1, rem.1])),
    (le_min B.2 (by linarith [prod.2, rem.2])).trans hhi⟩

end PermanssonResearch.ContinuousTime
