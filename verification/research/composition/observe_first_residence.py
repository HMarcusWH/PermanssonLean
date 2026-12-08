"""Exact physical residence probabilities for a checked, selected observation tree."""
from fractions import Fraction

from permansson_app.finite_world import parse_finite_world
from permansson_app.identity import rational_text
from permansson_app.receipts.belief_tree import check_belief_tree

from .belief_residence_trace import evaluate
from .contracts import require


def selected_residence_law(request, provider_receipt, *, target_states, deadline, duration):
    """Replay the selected actions on hidden P/U paths, with the readout before each action."""
    check_belief_tree(request, provider_receipt)
    model = parse_finite_world(request["model"])
    states = [(s, x) for s in model.strategic for x in model.world]
    require(type(deadline) is int and type(duration) is int and min(deadline, duration) >= 0
            and deadline + duration == request["horizon"], "wrong physical residence horizon")
    require(type(target_states) is list and len(target_states) <= len(states)
            and all(type(pair) is list and len(pair) == 2 and tuple(pair) in states
                    for pair in target_states), "invalid physical target states")
    targets = {tuple(pair) for pair in target_states}
    require(len(targets) == len(target_states), "duplicate physical target state")

    likelihood = {row["x"]: {o: Fraction(w) for o, w in row["weights"].items()}
                  for row in request["likelihoods"]}
    prior = {(row["s"], row["x"]): Fraction(row["mass"]) for row in request["prior"]}
    terminal = {z: Fraction(0) for z in states}
    probabilities = {mode: Fraction(0) for mode in ("retryable", "first_entry")}

    def visit(state, tree, mass, word):
        if tree is None:
            terminal[state] += mass
            for mode in probabilities:
                if evaluate(mode, deadline, duration, word):
                    probabilities[mode] += mass
            return
        s, x = state
        for branch in tree["observations"]:
            read_mass = mass * likelihood[x][branch["observation"]]
            if not read_mass:
                continue
            action = branch["selected_action"]
            for j, xp in enumerate(model.world):
                moved = read_mass * model.P[s, x, action][j]
                if not moved:
                    continue
                for i, sp in enumerate(model.strategic):
                    updated = moved * model.U[s, x, action, xp][i]
                    if updated:
                        successor = (sp, xp)
                        visit(successor, branch["next_tree"], updated, word + (successor in targets,))

    for state, mass in prior.items():
        if mass:
            visit(state, provider_receipt["optimal_policy_tree"], mass, (state in targets,))
    law = [rational_text(terminal[z]) for z in states]
    require(sum(terminal.values()) == 1 and law == provider_receipt["terminal_joint_law"],
            "physical replay disagrees with selected terminal law")
    return {**{mode: rational_text(p) for mode, p in probabilities.items()},
            "terminal_joint_law": law}
