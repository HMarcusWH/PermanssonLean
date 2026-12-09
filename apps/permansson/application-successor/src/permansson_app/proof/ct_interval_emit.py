"""Generate a literal receiving theorem for a replayed endpoint interval."""

from fractions import Fraction

from ..ct_contract import parse
from ..receipts.ct_interval import verify


def _real(x):
    return f"(({x.numerator} : ℝ) / {x.denominator})"


def _vector(v):
    return "![" + ", ".join(_real(x) for x in v) + "]"


def emit_endpoint(request, receipt):
    """Emit the actual model, time, score and claimed lower and upper bounds."""
    s = parse(request)
    if s.kind not in {"endpoint", "signed_endpoint"} or not verify(request, receipt):
        raise ValueError("a replayed finite endpoint receipt is required")
    lo, hi = map(Fraction, receipt["interval"])
    a = -s.score_bound if s.kind == "signed_endpoint" else Fraction(0)
    b = s.score_bound if s.kind == "signed_endpoint" else max(s.score)
    n = len(s.kernel)
    K = "![" + ", ".join(_vector(row) for row in s.kernel) + "]"
    name = f"PermanssonCT_{s.digest}"
    small = "norm_num [K, p, g, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]"
    # Witness each step of the vector recurrence. These identities avoid
    # exponentially expanding K^n during rational simplification.
    vals = list(s.score)
    declarations = []
    terms = []
    for k in range(s.order + 1):
        vk = _vector(vals)
        val = sum(a * b for a, b in zip(s.initial, vals))
        declarations.append(f"private noncomputable def v{k} : Fin {n} → ℝ := {vk}")
        step = "simp [v0, g]" if k == 0 else (
            f"rw [pow_succ' K {k-1}, ← Matrix.mulVec_mulVec, vector{k-1}]\n"
            f"  ext i\n  fin_cases i <;> norm_num [K, v{k-1}, v{k}, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]"
        )
        declarations.append(f"private theorem vector{k} : (K^{k}).mulVec g = v{k} := by\n  {step}")
        declarations.append(
            f"private theorem term{k} : expectation p (K^{k}) g = {_real(val)} := by\n"
            f"  change (∑ i, p i * ((K^{k}).mulVec g) i) = _\n"
            f"  rw [vector{k}]\n  norm_num [p, v{k}, Fin.sum_univ_succ]"
        )
        if k <= 1:
            matrix = "1" if k == 0 else "K"
            declarations.append(f"private theorem first{k} : expectation p {matrix} g = {_real(val)} := by simpa using term{k}")
            terms.append(f"first{k}")
        terms.append(f"term{k}")
        vals = [sum(a*b for a, b in zip(row, vals)) for row in s.kernel]
    certificates = "\n".join(declarations)
    term_list = ", ".join(terms)
    numeric = ("norm_num [expLower, expUpper, expPartial, expTail, scorePartial, coefficient, "
               f"Finset.sum_range_succ, Nat.factorial_succ, {term_list}]")
    return f"""import PermanssonResearch.ContinuousTime.ScoreEnclosure
import Mathlib.Tactic

open PermanssonResearch.ContinuousTime
namespace {name}
noncomputable def K : Matrix (Fin {n}) (Fin {n}) ℝ := {K}
noncomputable def p : Fin {n} → ℝ := {_vector(s.initial)}
noncomputable def g : Fin {n} → ℝ := {_vector(s.score)}
{certificates}
set_option maxHeartbeats 4000000 in
theorem endpoint_bound :
    {_real(lo)} ≤ expectation p (transition K ({_real(s.x)})) g ∧
    expectation p (transition K ({_real(s.x)})) g ≤ {_real(hi)} := by
  apply finite_score_enclosure (a := {_real(a)}) (b := {_real(b)}) (by norm_num)
    (by norm_num) (by norm_num) {s.order} (by norm_num) p K g
  · constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> {small}
    · intro i
      fin_cases i <;> {small}
  · intro i
    fin_cases i <;> {small}
  · {small}
  · intro i
    fin_cases i <;> {small}
  · intro i
    fin_cases i <;> {small}
  · {numeric}
  · {numeric}
#print axioms endpoint_bound
end {name}
"""
