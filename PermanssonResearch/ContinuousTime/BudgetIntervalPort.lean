import PermanssonResearch.ContinuousTime.ScoreEnclosure
import PermanssonResearch.ContinuousTime.WindowPerturbation

/-! Rational receivers for a conditional clock-error expression and its two model-specific legs. -/
namespace PermanssonResearch.ContinuousTime
open MeasureTheory

theorem error_enclosure {x e d lo hi : ℝ} (hx : 0 ≤ x) (he : e ≤ 1) (hd : 0 ≤ d)
    (N : ℕ) (trunc : x*d < N+2)
    (lower : lo ≤ 1 - (1-e)*expUpper (x*d) N)
    (upper : 1 - (1-e)*expLower (x*d) N ≤ hi) :
    lo ≤ errorBudget x e d ∧ errorBudget x e d ≤ hi := by
  have h := inverse_exp_bounds (mul_nonneg hx hd) N trunc
  have hn : 0 ≤ 1-e := sub_nonneg.mpr he
  unfold errorBudget
  exact ⟨lower.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left h.2 hn) 1),
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h.1 hn) 1).trans upper⟩

theorem two_leg_enclosure {x eb db ej dj lb ub lj uj m : ℝ}
    (b : lb ≤ errorBudget x eb db ∧ errorBudget x eb db ≤ ub)
    (j : lj ≤ errorBudget x ej dj ∧ errorBudget x ej dj ≤ uj) :
    m-ub-uj ≤ m-errorBudget x eb db-errorBudget x ej dj ∧
    m-errorBudget x eb db-errorBudget x ej dj ≤ m-lb-lj := by
  constructor <;> linarith [b.1, b.2, j.1, j.2]

/-- Supply actual same-clock comparisons and the original signed gap on the whole
domain. The receiver uses only the proven lower enclosure endpoint in the conclusion. -/
theorem qualified_window_margin {S Z : Type*} [MeasurableSpace Z]
    {H : ℕ → Type*} [∀ n, MeasurableSpace (H n)]
    {x m lower : ℝ} (hx : 0 ≤ x) (D : Set S) (B J : S → WindowComparison H)
    (obs : ∀ n, H n × (ℕ → ℝ) → Z) (hm : ∀ n, Measurable (obs n))
    (f : Z → ℝ) (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1)
    (gap : ∀ s ∈ D, m ≤ (∫ z, f z ∂(B s).originalLaw x obs) -
      (∫ z, f z ∂(J s).originalLaw x obs))
    (encloses : ∀ s ∈ D, lower ≤ m-errorBudget x (B s).initialError (B s).rowError -
      errorBudget x (J s).initialError (J s).rowError) :
    ∀ s ∈ D, lower ≤ (∫ z, f z ∂(B s).comparisonLaw x obs) -
      (∫ z, f z ∂(J s).comparisonLaw x obs) := by
  intro s hs
  exact (encloses s hs).trans (WindowComparison.full_domain_margin D B J hx obs hm f hf h0 h1
    (fun _ => m) gap s hs)

end PermanssonResearch.ContinuousTime
