"""Independent forward-flow check of the selected physical residence law."""

from collections import defaultdict
from fractions import Fraction

from permansson_app.engines.belief_tree import parse_belief_tree
from permansson_app.identity import rational_text
from permansson_app.receipts.belief_tree import check_belief_tree

from .contracts import require


def _clock(previous, in_target, time, deadline, success, first):
    """A live clock counts consecutive physical states. Success and loss absorb."""
    if previous == success or previous < 0:
        return previous
    if in_target:
        if previous == 0 and time > deadline:
            return -1
        return previous + 1
    if first and previous > 0:
        return -1
    return 0


def checked_residence_flow(request, provider_receipt, *, target_states, deadline, duration):
    problem = parse_belief_tree(request)
    check_belief_tree(request, provider_receipt)
    require(type(deadline) is int and type(duration) is int and min(deadline, duration) >= 0
            and deadline + duration == problem.horizon, "invalid physical monitor horizon")
    require(type(target_states) is list and len(target_states) <= len(problem.states)
            and all(type(row) is list and len(row) == 2 and tuple(row) in problem.states
                    for row in target_states), "invalid physical target domain")
    targets = {tuple(row) for row in target_states}
    require(len(targets) == len(target_states), "duplicate target state")

    success = duration + 1
    model = problem.model
    state_index = {state: i for i, state in enumerate(problem.states)}
    # Nodes are indexed only by public observation history. Hidden clocks are
    # keys of the probability calculation and never enter policy selection.
    nodes = {(): provider_receipt["optimal_policy_tree"]}
    flow = defaultdict(Fraction)
    for i, mass in enumerate(problem.prior):
        if mass:
            initial = int(problem.states[i] in targets)
            flow[(), i, initial, initial] = mass

    for t in range(1, problem.horizon + 1):
        following = defaultdict(Fraction)
        next_nodes = {}
        choices = {hist: {b["observation"]: b for b in node["observations"]}
                   for hist, node in nodes.items()}
        for (hist, i, first, retry), mass in flow.items():
            s, x = problem.states[i]
            for o, likelihood in zip(problem.observations, problem.likelihoods[model.world.index(x)]):
                if not likelihood:
                    continue
                branch = choices[hist][o]
                action = branch["selected_action"]
                require(action in model.feasible[s, x], "infeasible selected flow action")
                new_hist = hist + (o,)
                next_nodes[new_hist] = branch["next_tree"]
                for xp, physical in zip(model.world, model.P[s, x, action]):
                    if not physical:
                        continue
                    for sp, update in zip(model.strategic, model.U[s, x, action, xp]):
                        if not update:
                            continue
                        state = (sp, xp)
                        hit = state in targets
                        key = (new_hist, state_index[state], _clock(first, hit, t, deadline, success, True),
                               _clock(retry, hit, t, deadline, success, False))
                        following[key] += mass * likelihood * physical * update
        require(sum(following.values()) == 1, "forward monitor lost physical mass")
        flow, nodes = following, next_nodes

    terminal = [Fraction() for _ in problem.states]
    first_entry = retryable = Fraction()
    for (_, i, first, retry), mass in flow.items():
        terminal[i] += mass
        if first == success:
            first_entry += mass
        if retry == success:
            retryable += mass
    law = list(map(rational_text, terminal))
    require(all(node is None for node in nodes.values()) and law == provider_receipt["terminal_joint_law"],
            "forward flow differs from selected terminal law")
    return {"first_entry": rational_text(first_entry), "retryable": rational_text(retryable),
            "terminal_joint_law": law}
