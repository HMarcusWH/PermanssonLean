"""Reify point-start killed retention intervals on the original clock and skeleton law."""

from fractions import Fraction

from ..ct_contract import parse
from ..receipts.ct_interval import verify
from .ct_interval_emit import _real
from .finite_emit import rational_expr


def _vector(entries):
    return "![" + ", ".join(rational_expr(v) for v in entries) + "]"


def emit_killed(request, receipt):
    """Emit a literal finite strategic-world model and a real-time survival theorem."""
    subject = parse(request)
    if subject.kind != "killed" or not verify(request, receipt):
        raise ValueError("the killed receiving profile requires a replayed killed interval")
    if Fraction(1) not in subject.initial:
        raise ValueError("the killed receiving profile requires a point start")
    n = len(subject.kernel)
    start = subject.initial.index(Fraction(1))
    region = ", ".join(f"(0,{j})" for j, keep in enumerate(subject.region) if keep)
    region = "{" + region + "}" if region else "∅"
    kernel = "![" + ", ".join(_vector(row) for row in subject.kernel) + "]"
    rate, time = map(Fraction, (request["clock_rate"], request["time"]))
    lower, upper = map(Fraction, receipt["interval"])
    name = "Killed_" + subject.digest
    declarations = []
    terms = []
    # Backward survival from every state is an independent recurrence certificate.
    # Each step of the Lean proof rewrites with the preceding vector exactly once.
    values = tuple(Fraction(int(keep)) for keep in subject.region)
    for k in range(subject.order + 1):
        declarations.append(f"private def v{k} : Fin {n} → ℚ := {_vector(values)}")
        step = "rw [survive]" if k == 0 else f"rw [survive]\n  simp_rw [values{k-1}]"
        previous = f", v{k-1}" if k else ""
        simplify = (f"norm_num [K, w, Q, v{k}{previous}, FiniteWorldInput.inducedAtom, "
                    "FiniteWorldInput.controlledAtom, Fin.sum_univ_succ]")
        declarations.append(
            f"private theorem values{k} (y : State 1 {n}) : survive w Q {k} y = v{k} y.2 := by\n"
            f"  {step}\n  obtain ⟨i,j⟩ := y\n  fin_cases i\n  fin_cases j <;> {simplify}"
        )
        declarations.append(
            f"private theorem term{k} : (survive w Q {k} start : ℝ) = {_real(values[start])} := by\n"
            f"  rw [values{k}]\n  norm_num [v{k}, start]"
        )
        terms.append(f"term{k}")
        values = tuple(sum(p * v for p, v in zip(row, values)) if keep else Fraction(0)
                       for row, keep in zip(subject.kernel, subject.region))
    numeric = ("norm_num [r, expLower, expUpper, expPartial, expTail, survivalPartial, coefficient, "
               f"Finset.sum_range_succ, Nat.factorial_succ, {', '.join(terms)}]")
    return f"""import PermanssonResearch.ContinuousTime.KilledIntervalPort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MeasureTheory Set PermanssonResearch.ApplicationBridge
open PermanssonResearch.ApplicationBridge.EquilibriumTransportReceipt
open PermanssonResearch.Composition.FinitePrimitiveSurvival PermanssonResearch.ContinuousTime
namespace {name}
def K : Fin {n} → Fin {n} → ℚ := {kernel}
def w : FiniteWorldInput 1 {n} 1 where
  feasible := fun _ _ _ => True
  alpha := fun _ _ _ => 1
  world := fun _ i _ j => K i j
  update := fun _ _ _ _ _ => 1
  alpha_nonneg := by intros; decide
  alpha_zero_of_infeasible := by simp
  world_nonneg := by intro _ i _ j; fin_cases i <;> fin_cases j <;> norm_num [K]
  update_nonneg := by intros; decide
  alpha_sum_one := by simp
  world_sum_one := by intro _ i _; fin_cases i <;> norm_num [K, Fin.sum_univ_succ]
  update_sum_one := by simp
def Q : Finset (State 1 {n}) := {region}
def start : State 1 {n} := (0, {start})
noncomputable def r : PositiveRate := ⟨{_real(rate)}, by norm_num⟩
{chr(10).join(declarations)}
set_option maxHeartbeats 4000000 in
theorem killed_path_bound :
    let event := {{p | ∀ s ∈ Icc 0 {_real(time)}, visibleAt r s p ∈ (↑Q : Set _)}}
    let law := clockSkeletonLaw (model w) (Measure.dirac start)
    {_real(lower)} ≤ law.real event ∧ law.real event ≤ {_real(upper)} := by
  apply actual_killed_enclosure w Q start r (by norm_num) {subject.order} (by norm_num [r])
  · {numeric}
  · {numeric}
#print axioms killed_path_bound
end {name}
"""
