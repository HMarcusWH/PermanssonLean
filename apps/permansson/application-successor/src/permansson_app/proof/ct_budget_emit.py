"""Reify the independently checked one- or two-leg clock error expression."""
from fractions import Fraction

from ..ct_contract import parse
from ..receipts.ct_interval import verify
from .ct_interval_emit import _real


def emit_budget(request, receipt):
    subject = parse(request)
    if subject.kind not in ("error", "margin") or not verify(request, receipt):
        raise ValueError("the receiver requires matching conditional error or margin evidence")
    name = "ClockBudget_" + subject.digest
    lines = ["import PermanssonResearch.ContinuousTime.BudgetIntervalPort",
             "import Mathlib.Tactic", "open PermanssonResearch.ContinuousTime MeasureTheory", f"namespace {name}"]
    budgets = receipt["details"]["error_budgets"]
    terms = []
    for i, ((e, d), bounds) in enumerate(zip(subject.errors, budgets, strict=True)):
        lo, hi = (_real(Fraction(value)) for value in bounds)
        term = f"errorBudget {_real(subject.x)} {_real(e)} {_real(d)}"
        terms.append(term)
        lines += [f"theorem leg_{i} : {lo} ≤ {term} ∧ {term} ≤ {hi} := by",
                  f"  apply error_enclosure (N := {subject.order}) <;>",
                  "    norm_num [expLower, expUpper, expPartial, expTail, coefficient, "
                  "Finset.sum_range_succ, Nat.factorial_succ, pow_succ]", f"#print axioms leg_{i}"]
    if subject.kind == "margin":
        m = _real(subject.margin)
        lo, hi = (_real(Fraction(value)) for value in receipt["interval"])
        expr = f"{m} - ({terms[0]}) - ({terms[1]})"
        lines += [f"theorem conditional_margin : {lo} ≤ {expr} ∧ {expr} ≤ {hi} := by",
                  f"  have h := two_leg_enclosure (m := {m}) leg_0 leg_1",
                  "  constructor <;> linarith [h.1, h.2]", "#print axioms conditional_margin"]
        x = _real(subject.x)
        (eb, db), (ej, dj) = subject.errors
        lines += ["theorem compared_margin {S Z : Type*} [MeasurableSpace Z]",
                  "    {H : ℕ → Type*} [∀ n, MeasurableSpace (H n)]",
                  "    (D : Set S) (hD : D.Nonempty) (B J : S → WindowComparison H)",
                  "    (obs : ∀ n, H n × (ℕ → ℝ) → Z) (hm : ∀ n, Measurable (obs n))",
                  "    (f : Z → ℝ) (hf : Measurable f) (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1)",
                  f"    (legs : ∀ s ∈ D, (B s).initialError = {_real(eb)} ∧ (B s).rowError = {_real(db)} ∧",
                  f"      (J s).initialError = {_real(ej)} ∧ (J s).rowError = {_real(dj)})",
                  f"    (gap : ∀ s ∈ D, {m} ≤ (∫ z, f z ∂(B s).originalLaw {x} obs) -",
                  f"      (∫ z, f z ∂(J s).originalLaw {x} obs)) :",
                  f"    D.Nonempty ∧ ∀ s ∈ D, {lo} ≤ (∫ z, f z ∂(B s).comparisonLaw {x} obs) -",
                  f"      (∫ z, f z ∂(J s).comparisonLaw {x} obs) := by",
                  "  refine ⟨hD, qualified_window_margin (by norm_num) D B J obs hm f hf h0 h1 gap ?_⟩",
                  "  intro s hs", "  obtain ⟨b, d, j, k⟩ := legs s hs",
                  "  rw [b, d, j, k]", "  exact conditional_margin.1", "#print axioms compared_margin"]
    return "\n".join([*lines, f"end {name}", ""])
