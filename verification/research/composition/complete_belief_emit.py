"""Emit a bounded receiving-side Lean candidate for the complete-menu solver."""

from fractions import Fraction
from hashlib import sha256

from permansson_app.engines.belief_tree import parse_belief_tree
from permansson_app.proof.control_emit import _fin_case, _finset
from permansson_app.proof.finite_emit import input_definition, rational_expr

from .complete_belief import check_complete
from .contracts import require

MODULE = "PermanssonResearch.Composition.ReifiedCompleteBelief"


def _source_input(model):
    """Use the shared 2×2 emitter and extend literal reflection to the research profile."""
    S, X, A = model.strategic, model.world, model.actions
    ns, nx, na = len(S), len(X), len(A)
    if max(ns, nx, na) <= 2:
        return input_definition(model)[0]
    require(1 <= ns <= 2 and 1 <= nx <= 3 and 1 <= na <= 3, "source dimension")
    axes = [("s", S), ("x", X), ("a", A), ("xp", X), ("sp", S)]

    def table(depth, term):
        def descend(i, args):
            if i == depth:
                return term(*args)
            variable, labels = axes[i]
            return _fin_case(variable, [descend(i + 1, (*args, label)) for label in labels], len(labels))
        return descend(0, ())

    def world(s, x, a, xp):
        row = model.P.get((s, x, a))
        return rational_expr(row[X.index(xp)] if row is not None else Fraction(x == xp))

    def update(s, x, a, xp, sp):
        row = model.U.get((s, x, a, xp))
        return rational_expr(row[S.index(sp)] if row is not None else Fraction(s == sp))

    fields = [("feasible", 3, lambda s, x, a: "true" if a in model.feasible[s, x] else "false"),
              ("alpha", 3, lambda s, x, a: rational_expr(model.alpha[s, x][A.index(a)])),
              ("world", 4, world), ("update", 5, update)]
    lines = [f"def input : FiniteWorldInput {ns} {nx} {na} where"]
    for field, depth, term in fields:
        args = " ".join(name for name, _ in axes[:depth])
        expression = table(depth, term)
        if field == "feasible":
            expression = f"({expression}) = true"
        lines.append(f"  {field} := fun {args} => {expression}")
    lines.extend(f"  {prop} := by decide +kernel" for prop in
                 ("alpha_nonneg", "alpha_zero_of_infeasible", "world_nonneg", "update_nonneg",
                  "alpha_sum_one", "world_sum_one", "update_sum_one"))
    return lines


def emit_complete_belief(request, receipt):
    """Reflect a checked provider or prove absence on the literal source rows."""
    result = check_complete(request, receipt)
    problem = parse_belief_tree(request)
    model = problem.model
    source = _source_input(model)
    ns, nx, na = len(model.strategic), len(model.world), len(model.actions)
    horizon = problem.horizon
    no = len(problem.observations)

    def rational(value):
        return rational_expr(Fraction(value))

    def joint(values):
        return _fin_case("y.1", [
            _fin_case("y.2", [rational(values[s * nx + x]) for x in range(nx)], nx)
            for s in range(ns)], ns)

    def tree(row, depth):
        action = model.actions.index(row["selected_action"]) if row and not row["unreachable"] else 0
        if depth == horizon:
            return f"(({action} : Fin {na}), fun _ => PUnit.unit)"
        children = row["next_tree"]["observations"] if row and not row["unreachable"] else [None] * no
        var = f"o{depth}"
        return f"(({action} : Fin {na}), fun {var} => " + _fin_case(
            var, [tree(child, depth + 1) for child in children], no) + ")"

    menus = [_finset([model.actions.index(a) for a in model.feasible[s, x]], na)
             for s, x in problem.states]
    likelihood = _fin_case("x", [
        _fin_case("o", [rational(value) for value in row], no) for row in problem.likelihoods], nx)
    lines = ["import PermanssonResearch.Composition.CompleteBlindValue", "",
             "namespace " + MODULE,
             "open PermanssonResearch.ApplicationBridge",
             "open PermanssonResearch.ApplicationBridge.ControlTableReceipt",
             "open PermanssonResearch.ApplicationBridge.BeliefTreeReceipt",
             "open PermanssonResearch.ReverseSolver", "open PermanssonResearch.Composition",
             "open MeasureTheory", "set_option autoImplicit false", "set_option maxHeartbeats 0",
             "set_option maxRecDepth 8192", *source,
             f"def options : Fin ({ns} * {nx}) → Finset (Fin {na}) := fun y => "
             + _fin_case("y", menus, ns * nx),
             "theorem menu_exact : AdmittedExactly input options := by",
             "  unfold AdmittedExactly", "  simp only [input]", "  decide +kernel",
             f"def likelihood : Fin {nx} → Fin {no} → ℚ := fun x o => {likelihood}",
             f"def obsInput : RationalObservationInput {ns} {nx} {na} {no} where",
             "  worldInput := input", "  likelihood := likelihood",
             "  likelihood_nonneg := by decide +kernel", "  likelihood_sum_one := by decide +kernel",
             f"def prior : RationalBelief {ns} {nx} where",
             "  weight := fun y => " + joint(problem.prior),
             "  nonneg := by decide +kernel", "  sum_one := by decide +kernel",
             f"def reward : Joint {ns} {nx} → ℚ := fun y => " + joint(problem.terminal_rewards)]

    def optional(value):
        return "none" if value is None else f"some ({rational(value)})"

    def declaration(name, conclusion, proof):
        lines.extend([f"theorem {name} : {conclusion} :=", "  " + proof])
        names.append(name)

    names = ["menu_exact"]
    declaration("blind_value",
                f"completeBlindValue obsInput options reward {horizon} prior.weight = "
                + optional(result["blind"]), "by decide +kernel")
    declaration("gain", f"completeObservationGain obsInput options reward prior {horizon} = "
                + optional(result["gain"]), "by decide +kernel")
    if receipt is None:
        declaration("absent", f"completeRootValue obsInput options reward prior {horizon} = none",
                    "by decide +kernel")
        declaration("no_legal_policy",
                    f"¬ ∃ π : Belief.Behavioral (Fin {na}) (Fin {no}) ({horizon}+1), "
                    f"RootLegal obsInput prior options {horizon} π",
                    f"(completeRootValue_none_iff obsInput options reward prior {horizon}).mp absent")
    else:
        roots = _fin_case("o", [tree(row, 1) for row in receipt["optimal_policy_tree"]["observations"]], no)
        lines += [f"def roots : Fin {no} → Belief.Tree (Fin {na}) (Fin {no}) {horizon} := fun o => {roots}",
                  "def optimum : ℚ := " + rational(result["optimum"]),
                  f"def law : Joint {ns} {nx} → ℚ := fun y => " + joint(result["selected_terminal_law"])]
        declaration("receipt_checked",
                    f"CompleteTreeChecks obsInput options reward prior {horizon} roots optimum law",
                    "by decide +kernel")
        sound = (f"(completeTreeChecks_sound obsInput options reward prior {horizon} roots optimum law "
                 "menu_exact receipt_checked)")
        declaration("behavioral_bound",
                    f"∀ π : Belief.Behavioral (Fin {na}) (Fin {no}) ({horizon}+1), "
                    f"RootLegal obsInput prior options {horizon} π → "
                    f"actualValue obsInput prior reward {horizon} π ≤ (optimum : ℝ)", sound + ".2.1")
        declaration("selected_legal", f"RootLegal obsInput prior options {horizon} (selectedPolicy {horizon} roots)",
                    sound + ".2.2.1")
        declaration("selected_value", f"actualValue obsInput prior reward {horizon} "
                    f"(selectedPolicy {horizon} roots) = (optimum : ℝ)", sound + ".2.2.2.1")
        declaration("selected_terminal", f"∀ z : Joint {ns} {nx}, "
                    f"(∫ q, (if Belief.Model.terminal ({horizon}+1) q.1 q.2 = z then (1 : ℝ) else 0) "
                    f"∂((model obsInput prior).chronologicalLaw ({horizon}+1) 0 (realPrior prior) "
                    f"(selectedPolicy {horizon} roots)).pmf.toMeasure) = (law z : ℝ)", sound + ".2.2.2.2")
    if result["blind"] is None:
        declaration("no_legal_sequence", f"¬ ∃ seq : List (Fin {na}), seq.length = {horizon} ∧ "
                    "seqLegal obsInput options seq prior.weight = true",
                    f"(completeBlindValue_none_iff obsInput options reward {horizon} prior.weight).mp blind_value")
    else:
        bound = rational(result["blind"])
        declaration("actual_blind", f"(∃ seq : List (Fin {na}), seq.length = {horizon} ∧ "
                    f"seqLegal obsInput options seq prior.weight = true ∧ RootLegal obsInput prior options "
                    f"{horizon} (blindPolicy {horizon} seq) ∧ actualValue obsInput prior reward {horizon} "
                    f"(blindPolicy {horizon} seq) = (({bound} : ℚ) : ℝ)) ∧ ∀ seq : List (Fin {na}), "
                    f"seq.length = {horizon} → seqLegal obsInput options seq prior.weight = true → "
                    f"actualValue obsInput prior reward {horizon} (blindPolicy {horizon} seq) ≤ (({bound} : ℚ) : ℝ)",
                    f"completeBlindValue_actual obsInput options reward prior {horizon} ({bound}) blind_value")
    lines.append("end " + MODULE)
    names = [MODULE + "." + name for name in names]
    lines.extend("#print axioms " + name for name in names)
    text = "\n".join(lines) + "\n"
    require(len(text.encode()) <= 512 * 1024, "complete belief source exceeds literal reflection limit")
    return text, {"request_sha256": result["request_sha256"], "provider_sha256": result["provider_sha256"],
                  "source_sha256": sha256(text.encode()).hexdigest(), "theorem_qualified_names": names,
                  "lean_status": "NOT_EXECUTED", "origin_authenticated": False, "independent_acceptance": False}
