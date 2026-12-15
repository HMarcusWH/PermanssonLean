"""Finite information, causal and observation calculations on declared models."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

from . import observation_common as inputs

OPERATIONS = {
    "belief_alpha": ("Construct an act-first alpha envelope and replay a maximizing observation tree",
                     ["18.1", "18.2"]),
    "mediated_actions": ("Retain joint action marks and test factorization of a finite mediator", ["24.1", "33.2"]),
    "legal_fibres": ("Find the least feasible action on each complete key fibre", ["24.5"]),
    "autonomous_keys": ("Check all controlled key rows and close the initial key support", ["24.3"]),
    "word_filter": ("Filter a transition-first word with separate policy weights", ["35.1"]),
    "finite_mediation": ("Identify requested nested means on used product-model support", ["25.1"]),
    "joint_response": ("Compare observed laws and structural joint interventions", ["25.2"]),
    "completion_bounds": ("Bound an equal-weight state with missing observations", ["28.5"]),
    "poisson_thinning": ("Compare reported Poisson laws at a fixed exposure", ["N.2"]),
    "reserve_lag": ("Trace clipped reserve dynamics before and after zero replacement", ["N.4", "N.5"]),
}

EXAMPLES = {
    "belief_alpha": {
        "chronology": "action_transition_observation", "prior": ["1/2", "1/2"], "terminal": ["0", "1"],
        "steps": [
            {"transition": [[["1", "0"], ["0", "1"]], [["1", "0"], ["0", "1"]]],
             "sensor": [[["1", "0"], ["0", "1"]], [["1", "0"], ["1", "0"]]]},
            {"transition": [[["0", "1"], ["1", "0"]], [["1", "0"], ["0", "1"]]],
             "sensor": [[["1", "0"], ["1", "0"]], [["1", "0"], ["1", "0"]]]}]},
    "mediated_actions": {"joint": [[["1/2", "0"], ["0", "1/2"]]],
                         "transition": [[[["1"], ["1"]], [["1"], ["1"]]]]},
    "legal_fibres": {"initial": ["1", "0"], "keys": [0, 0],
                     "legal": [[True, False], [False, True]], "rewards": [["0", "1"], ["1", "0"]]},
    "autonomous_keys": {
        "initial": ["1", "0", "0"], "keys": [0, 0, 1],
        "transitions": [[["0", "1/2", "1/2"], ["1/2", "0", "1/2"]],
                        [None, ["0", "1/2", "1/2"]], [["0", "0", "1"], None]]},
    "word_filter": {
        "chronology": "action_transition_observation", "prior": ["1", "0"],
        "steps": [{"action": 1, "policy": ["1/3", "2/3"],
                   "transition": [["1/4", "3/4"], ["0", "1"]],
                   "sensor": [["1", "0"], ["1/3", "2/3"]], "observed": 1}]},
    "finite_mediation": {
        "model": {"covariates": ["1"], "assignment": [["1/2", "1/2"]],
                  "mediator_noise": [["1/3", "2/3"]], "outcome_noise": [["1"]],
                  "mediator": [[[0, 1], [1, 0]]],
                  "outcome": [[[["1"], ["3"]], [["2"], ["4"]]]]},
        "pairs": [[0, 0], [0, 1], [1, 0], [1, 1]]},
    "joint_response": {
        "left": {"covariates": ["1"], "assignment": [["1/2", "1/2"]],
                 "mediator_noise": [["1"]], "outcome_noise": [["1"]],
                 "mediator": [[[0], [1]]], "outcome": [[[["0"], ["1"]], [["0"], ["1"]]]]},
        "right": {"covariates": ["1"], "assignment": [["1/2", "1/2"]],
                  "mediator_noise": [["1"]], "outcome_noise": [["1"]],
                  "mediator": [[[0], [1]]], "outcome": [[[["0"], ["0"]], [["1"], ["1"]]]]},
        "treatment": 1, "mediator": 0},
    "completion_bounds": {
        "days": 7, "channels": [[["1", "1"], ["1", "0"], ["0", None], ["1", "1"],
                                 ["1/2", "1"], ["1", "0"], ["1", "0"]]]},
    "poisson_thinning": {
        "exposure": "3", "candidates": [["2", "1/2"], ["4", "1/4"], ["2", "1"]], "reference": 0},
    "reserve_lag": {
        "initial": ["0", "0", "1/2"], "tau": "1", "delta": "1/2", "memory_weight": "1/2",
        "world_coefficients": ["0", "0", "0", "1"], "actions": ["1", "1", "0"]},
}


def _fibres(data):
    initial, keys, masks, rewards = inputs.fibres(data)
    common = [set(range(len(masks[0]))) for _ in range(max(keys) + 1)]
    for key, mask in zip(keys, masks):
        common[key].intersection_update(i for i, ok in enumerate(mask) if ok)
    rule = [min(menu) for menu in common] if all(common) else None
    payoff = None
    if rule is not None:
        payoff = str(sum(p * rewards[s][rule[keys[s]]] for s, p in enumerate(initial)))
    return {"menus": [sorted(menu) for menu in common], "rule": rule, "rule_reward": payoff}


def _autonomous(data):
    initial, keys, blocks = inputs.autonomous(data)
    n = max(keys) + 1
    kernel = [None] * n
    for s, block in enumerate(blocks):
        for action, row in enumerate(block):
            if row is None:
                continue
            pushed = [Fraction()] * n
            for key, mass in zip(keys, row):
                pushed[key] += mass
            key = keys[s]
            if kernel[key] is not None and kernel[key] != pushed:
                return {"kernel": None, "reachable": None, "conflict": [s, action]}
            kernel[key] = pushed
    reached = {k for k, mass in zip(keys, initial) if mass}
    todo = list(reached)
    while todo:
        for j, p in enumerate(kernel[todo.pop()]):
            if p and j not in reached:
                reached.add(j)
                todo.append(j)
    return {"kernel": [list(map(str, row)) for row in kernel],
            "reachable": sorted(reached), "conflict": None}


def _word(data):
    mass, steps = inputs.word(data)
    prefixes = []
    policy = Fraction(1)

    def record():
        total = sum(mass)
        prefixes.append({"endpoint": list(map(str, mass)), "likelihood": str(total),
                         "posterior": [str(x / total) for x in mass] if total else None,
                         "policy_weight": str(policy), "joint": [str(policy * x) for x in mass]})

    record()
    for chosen, transition, sensor, obs in steps:
        predicted = [sum(x * p for x, p in zip(mass, column)) for column in zip(*transition)]
        mass = [x * row[obs] for x, row in zip(predicted, sensor)]
        policy *= chosen
        record()
    return {"prefixes": prefixes}


def _atoms(model):
    p, e, u, v, m, g = model
    for c, pc in enumerate(p):
        for t, et in enumerate(e[c]):
            for i, pu in enumerate(u[c]):
                label = m[c][t][i]
                for j, pv in enumerate(v[c]):
                    mass = pc * et * pu * pv
                    if mass:
                        yield c, t, label, g[c][t][label][j], mass


def _mediation(data):
    model, pairs = inputs.mediation(data)
    p, e, _, _, _, g = model
    cells, numerators = defaultdict(Fraction), defaultdict(Fraction)
    for c, t, m, y, mass in _atoms(model):
        cells[c, t, m] += mass
        numerators[c, t, m] += mass * y
    nested = {}
    for t, r in pairs:
        value = Fraction()
        for c, pc in enumerate(p):
            if not pc:
                continue
            if not e[c][r]:
                raise ValueError(f"missing mediator assignment at covariate {c}, treatment {r}")
            for m in range(len(g[c][r])):
                w = cells[c, r, m]
                if not w:
                    continue
                if not cells[c, t, m]:
                    raise ValueError(f"unsupported outcome cell {(c, t, m)}")
                value += (w / e[c][r]) * numerators[c, t, m] / cells[c, t, m]
        nested[t, r] = value
    effects = None
    if {(0, 0), (1, 0), (1, 1)} <= nested.keys():
        a, b, d = nested[0, 0], nested[1, 0], nested[1, 1]
        effects = {"direct": str(b - a), "mediated": str(d - b), "total": str(d - a)}
    return {"means": [str(nested[pair]) for pair in pairs], "effects_0_to_1": effects,
            "positive_cells": [[*k, str(w), str(numerators[k] / w)]
                               for k, w in sorted(cells.items()) if w]}


def _joint(data):
    left, right, t, m = inputs.joint(data)

    def laws(model):
        observed, response = defaultdict(Fraction), defaultdict(Fraction)
        for c, a, b, y, mass in _atoms(model):
            observed[c, a, b, y] += mass
        p, _, _, v, _, g = model
        for c, pc in enumerate(p):
            for j, pv in enumerate(v[c]):
                if pc * pv:
                    response[g[c][t][m][j]] += pc * pv
        return observed, response

    x, a = laws(left)
    y, b = laws(right)
    return {"same_observations": x == y, "same_response": a == b,
            "responses": [[[str(v), str(w)] for v, w in sorted(law.items())] for law in (a, b)]}


def _completion(data):
    channels = inputs.completion(data)
    table = []
    total = observed = Fraction()
    for entries in channels:
        weight = sum(w for w, _ in entries)
        score = sum((w * r for w, r in entries if w), Fraction())
        q = weight / len(entries)
        table.append({"coverage": str(q), "observed": str(score / weight) if weight else None,
                      "evaluable": q >= Fraction(4, 5)})
        total += q
        observed += score / len(entries)
    mean = total / len(channels)
    low = observed / len(channels)
    high = low + 1 - mean
    label = "unevaluable"
    if mean >= Fraction(2, 3):
        label = "active" if low >= Fraction(3, 5) else "inactive" if high < Fraction(3, 5) else "unknown"
    return {"channels": table, "coverage": str(mean), "observed": str(observed / total) if total else None,
            "lower": str(low), "upper": str(high), "width": str(1 - mean), "classification": label}


def _thinning(data):
    d, candidates, reference = inputs.thinning(data)
    products = [r * q for r, q in candidates]
    return {"rate_products": list(map(str, products)), "poisson_means": [str(d * x) for x in products],
            "compatible": [i for i, x in enumerate(products) if x == products[reference]]}


def _reserve(data):
    initial, tau, delta, weight, (b, k, h, e), actions = inputs.reserve(data)

    def clip(x):
        return min(1, max(0, x))

    def trajectory(schedule):
        z, memory, stock = initial
        path = [list(map(str, initial))]
        for action in schedule:
            z = clip(b + k * z + h * memory + e * stock)
            memory += weight * (z - memory)
            stock = clip(stock + tau * action * (1 - stock) - delta * stock)
            path.append([str(z), str(memory), str(stock)])
        return path

    before, after = trajectory(actions), trajectory([0] * len(actions))
    lag = next((i for i, (x, y) in enumerate(zip(before, after)) if x[:2] != y[:2]), None)
    return {"baseline": before, "zero": after, "first_projected_difference": lag,
            "stock_coefficient_zero": e == 0}


def _device(data):
    joint, kernel = inputs.device(data)
    rows = []
    for law, block in zip(joint, kernel):
        first = list(map(sum, law))
        second = list(map(sum, zip(*law)))
        independent = True
        marked = []
        marginal = [Fraction()] * len(joint)
        for i, row in enumerate(law):
            outcomes = []
            for j, mass in enumerate(row):
                independent &= mass == first[i] * second[j]
                atoms = [mass * x for x in block[i][j]]
                outcomes.append(list(map(str, atoms)))
                for state, x in enumerate(atoms):
                    marginal[state] += x
            marked.append(outcomes)
        rows.append({"first": list(map(str, first)), "second": list(map(str, second)),
                     "product": independent, "marked": marked, "next": list(map(str, marginal))})
    return {"rows": rows}


def _alpha(data):
    prior, steps, reward = inputs.alpha(data)
    n = len(prior)
    # Layer k records all plans with k decisions left. Children index layer k-1.
    vectors = [reward]
    layers = [[{"action": None, "children": [], "alpha": list(map(str, reward))}]]
    for transition, sensor in reversed(steps):
        plans, scores = [], []
        for a, matrix in enumerate(transition):
            for choices in product(range(len(vectors)), repeat=len(sensor[a][0])):
                continuation = [sum(w * vectors[j][z] for w, j in zip(row, choices))
                                for z, row in enumerate(sensor[a])]
                alpha = [sum(p * v for p, v in zip(row, continuation)) for row in matrix]
                scores.append(alpha)
                plans.append({"action": a, "children": list(choices), "alpha": list(map(str, alpha))})
        layers.append(plans)
        vectors = scores
    values = [sum(p * v for p, v in zip(prior, vector)) for vector in vectors]
    optimum = max(values)
    winners = [i for i, x in enumerate(values) if x == optimum]

    # Reconstruct the selected contingent plan by explicit Bayesian updates.
    trace = []
    terminal = [Fraction()] * n

    def replay(word, index, probability, belief):
        t = len(word)
        node = layers[len(steps) - t][index]
        a = node["action"]
        item = {"observations": word, "plan": index, "action": a, "mass": str(probability),
                "posterior": list(map(str, belief)) if probability else None, "branches": None}
        trace.append(item)
        if a is None:
            for z, p in enumerate(belief):
                terminal[z] += probability * p
            return
        transition, sensor = steps[t]
        predict = [sum(x * p for x, p in zip(belief, col)) for col in zip(*transition[a])]
        numerators = [[x * row[o] for x, row in zip(predict, sensor[a])] for o in range(len(node["children"]))]
        if probability:
            item["branches"] = [str(sum(row)) for row in numerators]
        for o, child in enumerate(node["children"]):
            q = sum(numerators[o])
            updated = [x / q for x in numerators[o]] if q else prior
            replay(word + [o], child, probability * q, updated)

    replay([], winners[0], Fraction(1), prior)
    return {"layers": layers, "maximizers": winners, "selected": winners[0],
            "value": str(optimum), "trace": trace, "terminal_law": list(map(str, terminal))}


def compute(operation: str, subject: dict) -> dict:
    functions = {"belief_alpha": _alpha, "mediated_actions": _device,
                 "legal_fibres": _fibres, "autonomous_keys": _autonomous, "word_filter": _word,
                 "finite_mediation": _mediation, "joint_response": _joint,
                 "completion_bounds": _completion, "poisson_thinning": _thinning, "reserve_lag": _reserve}
    if type(operation) is not str or operation not in functions:
        raise ValueError("unknown observation operation")
    return functions[operation](subject)
