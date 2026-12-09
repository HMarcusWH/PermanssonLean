import PermanssonResearch.ContinuousTime.MarkedClockPath
import PermanssonResearch.ContinuousTime.ExitLifetime

namespace PermanssonResearch.ContinuousTime
open MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

/-- State 0 leaks with probability e at a virtual tick; state 1 is absorbing. -/
noncomputable def leaking (e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1-e, e; 0, 1]

theorem leaking_stochastic {e : ℝ} (he : 0 ≤ e) (h1 : e ≤ 1) : Stochastic (leaking e) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [leaking] <;> linarith
  · intro i
    fin_cases i <;> simp [leaking, Fin.sum_univ_succ]

private theorem zero_atom_power (K : Matrix (Fin 2) (Fin 2) ℝ) (e : ℝ)
    (h0 : K 0 0 = 1-e) (h1 : K 1 0 = 0) (n : ℕ) : (K^n) 0 0 = (1-e)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [h0, h1, ih, pow_succ]

private theorem zero_atom_semigroup (K : Matrix (Fin 2) (Fin 2) ℝ) (e x : ℝ)
    (h0 : K 0 0 = 1-e) (h1 : K 1 0 = 0) : transition K x 0 0 = Real.exp (-(x*e)) := by
  have H := entry_series K x 0 0
  simp_rw [zero_atom_power K e h0 h1] at H
  exact H.unique ((show x*((1-e)-1) = -(x*e) by ring) ▸ poisson_generating x (1-e))

theorem analytical_two_state (e x : ℝ) : transition (leaking e) x 0 0 = Real.exp (-(x*e)) :=
  zero_atom_semigroup _ e x (by simp [leaking]) (by simp [leaking])

theorem tiny_leak_retention (e x : ℝ) :
    retained (leaking e) ({0} : Set (Fin 2)) x 0 = Real.exp (-(x*e)) := by
  have h := zero_atom_semigroup (killed (leaking e) ({0} : Set (Fin 2))) e x
    (by simp [killed, leaking]) (by simp [killed])
  simpa [retained, Fin.sum_univ_succ, regionIndicator] using h

theorem positive_leak_is_not_closed {e x : ℝ} (he : 0 < e) (hx : 0 < x) :
    retained (leaking e) ({0} : Set (Fin 2)) x 0 < 1 := by
  rw [tiny_leak_retention, Real.exp_lt_one_iff]
  exact neg_lt_zero.mpr (mul_pos hx he)

theorem absorbing_region_all_times (x : ℝ) :
    retained (leaking 0) ({0} : Set (Fin 2)) x 0 = 1 := by simp [tiny_leak_retention]

noncomputable def alternating : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]

private theorem alternating_spin (n : ℕ) :
    (alternating^n) 0 0 - (alternating^n) 0 1 = (-1 : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    simp [Fin.sum_univ_succ, alternating, pow_succ] at *
    linarith

/-- Symmetric alternation returns after an even number of ticks. Its endpoint
    mass and its uninterrupted retention have distinct closed forms. -/
theorem symmetric_endpoint_and_retention {x : ℝ} (hx : 0 ≤ x) :
    transition alternating x 0 0 = (1 + Real.exp (-(2*x))) / 2 ∧
    retained alternating ({0} : Set (Fin 2)) x 0 = Real.exp (-x) := by
  have K : Stochastic alternating := by
    constructor
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [alternating]
    · intro i; fin_cases i <;> norm_num [alternating, Fin.sum_univ_succ]
  have E := (entry_series alternating x 0 0).sub (entry_series alternating x 0 1)
  simp_rw [← mul_sub, alternating_spin] at E
  have V := E.unique (poisson_generating x (-1))
  have U := (poissonized_stochastic K hx).row 0
  simp [Fin.sum_univ_succ] at U
  have he : x*(-1-1) = -(2*x) := by ring
  rw [he] at V
  constructor
  · linarith
  · have h := zero_atom_semigroup (killed alternating ({0} : Set (Fin 2))) 1 x
          (by simp [killed, alternating]) (by simp [killed])
    simpa [retained, Fin.sum_univ_succ, regionIndicator] using h

open scoped Matrix.Norms.Operator in
/-- The physical-time derivative at zero recovers the original rate matrix. -/
theorem calendar_generator_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => transition K (r*t)) (generator K r) 0 := by
  have E := hasDerivAt_exp_smul_const K (0 : ℝ)
  have f : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 ((hasDerivAt_id (0 : ℝ)).neg)
  have D : HasDerivAt (transition K) (K - 1) 0 := by
    change HasDerivAt ((fun x : ℝ => Real.exp (-x)) • fun u : ℝ => NormedSpace.exp (u • K)) (K-1) 0
    simpa [sub_eq_add_neg, add_comm] using f.smul E
  simpa [generator, Function.comp_def] using D.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_mul r) (by simp)

/-- A positive-rate clock still ticks visibly often in the record while
    identity skeleton rows give a zero calendar generator. -/
theorem virtual_ticks_zero_generator (r : PositiveRate) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    generator (1 : Matrix (Fin 2) (Fin 2) ℝ) r.val = 0 ∧
    0 < uniformSequence {u | N < (clockOf r u).count t} := by
  exact ⟨by simp [generator], no_deterministic_tick_cap r ht N⟩

theorem too_small_dominating_rate :
    ¬ ∀ i, -generator (leaking 1) 2 i i ≤ (1 : ℝ) := by
  intro h
  have H := h 0
  norm_num [generator, leaking] at H

end PermanssonResearch.ContinuousTime
