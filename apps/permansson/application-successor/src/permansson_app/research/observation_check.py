"""Recompute observation witnesses independently of their producers."""

from collections import defaultdict
from fractions import Fraction

from . import observation_common as inputs


def _equal(left, right):
    if type(left) is not type(right):
        return False
    if type(left) is dict:
        return left.keys() == right.keys() and all(_equal(x, right[k]) for k, x in left.items())
    if type(left) is list:
        return len(left) == len(right) and all(_equal(x, y) for x, y in zip(left, right))
    return left == right


def _fibres(data):
    initial, keys, masks, rewards = inputs.fibres(data)
    common = [[a for a in range(len(masks[0]))
               if all(mask[a] for key, mask in zip(keys, masks) if key == k)] for k in sorted(set(keys))]
    if [] in common:
        return {"menus": common, "rule": None, "rule_reward": None}
    value = Fraction()
    for k, menu in enumerate(common):
        value += sum(initial[i] * rewards[i][menu[0]] for i in range(len(keys)) if keys[i] == k)
    return {"menus": common, "rule": [row[0] for row in common], "rule_reward": str(value)}


def _autonomous(data):
    initial, keys, blocks = inputs.autonomous(data)
    fibres = [[i for i, k in enumerate(keys) if k == j] for j in sorted(set(keys))]
    matrix, failures = [], []
    for group in fibres:
        choices = [(s, a, [sum(row[j] for j in target) for target in fibres])
                   for s in group for a, row in enumerate(blocks[s]) if row is not None]
        matrix.append(choices[0][2])
        failures.extend((i, a) for i, a, row in choices if row != matrix[-1])
    if failures:
        return {"kernel": None, "reachable": None, "conflict": list(min(failures))}
    live = {k for k, group in enumerate(fibres) if sum(initial[i] for i in group)}
    for _ in fibres:
        live |= {j for i in live for j, p in enumerate(matrix[i]) if p > 0}
    return {"kernel": [list(map(str, row)) for row in matrix],
            "reachable": sorted(live), "conflict": None}


def _word(data):
    # Sequential Bayes normalization, with a second recursion for actual joint mass.
    prior, steps = inputs.word(data)
    likelihood = weight = Fraction(1)
    belief = actual = prior
    prefixes = []
    for t in range(len(steps) + 1):
        if t:
            p, transition, sensor, obs = steps[t - 1]
            conditional = [Fraction()] * len(prior)
            joint = [Fraction()] * len(prior)
            for i, row in enumerate(transition):
                for j, prob in enumerate(row):
                    kernel = prob * sensor[j][obs]
                    conditional[j] += belief[i] * kernel
                    joint[j] += actual[i] * p * kernel
            branch = sum(conditional)
            likelihood *= branch
            weight *= p
            belief = [x / branch for x in conditional] if branch else prior
            actual = joint
        prefixes.append({"endpoint": [str(likelihood * x) for x in belief],
                         "likelihood": str(likelihood), "policy_weight": str(weight),
                         "posterior": list(map(str, belief)) if likelihood else None,
                         "joint": list(map(str, actual))})
    return {"prefixes": prefixes}


def _mediation(data):
    # Compute structural potential outcomes directly, without dividing observed cells.
    (p, assignment, u, v, m, g), pairs = inputs.mediation(data)
    cells = []
    for c, pc in enumerate(p):
        for t, et in enumerate(assignment[c]):
            for b, response in enumerate(g[c][t]):
                mass = pc * et * sum(prob for i, prob in enumerate(u[c]) if m[c][t][i] == b)
                if mass:
                    value = sum(y * w for y, w in zip(response, v[c]))
                    cells.append([c, t, b, str(mass), str(value)])
    support = {(c, t, b) for c, t, b, _, _ in cells}
    values = {}
    for t, r in pairs:
        total = Fraction()
        for c, pc in enumerate(p):
            for i, pu in enumerate(u[c]):
                if pc * pu:
                    b = m[c][r][i]
                    if (c, r, b) not in support or (c, t, b) not in support:
                        raise ValueError("positivity fails at a required cell")
                    for j, pv in enumerate(v[c]):
                        total += pc * pu * pv * g[c][t][b][j]
        values[t, r] = total
    effects = None
    if all(key in values for key in [(0, 0), (1, 0), (1, 1)]):
        total = values[1, 1] - values[0, 0]
        direct = values[1, 0] - values[0, 0]
        effects = {"total": str(total), "direct": str(direct), "mediated": str(total - direct)}
    return {"positive_cells": cells, "means": [str(values[k]) for k in pairs], "effects_0_to_1": effects}


def _joint(data):
    # First group noise by mediator, then group outcome noise by value.
    left, right, t, b = inputs.joint(data)
    observations, responses = [], []
    for p, assignment, u, v, m, g in (left, right):
        law, response = defaultdict(Fraction), defaultdict(Fraction)
        for c, pc in enumerate(p):
            for a, prob in enumerate(assignment[c]):
                for label, scores in enumerate(g[c][a]):
                    mass = pc * prob * sum(w for w, z in zip(u[c], m[c][a]) if z == label)
                    for w, y in zip(v[c], scores):
                        if mass * w:
                            law[c, a, label, y] += mass * w
            for pu in u[c]:
                for y, pv in zip(g[c][t][b], v[c]):
                    if pc * pu * pv:
                        response[y] += pc * pu * pv
        observations.append(law)
        responses.append([[str(y), str(response[y])] for y in sorted(response)])
    return {"same_observations": observations[0] == observations[1],
            "same_response": responses[0] == responses[1], "responses": responses}


def _completion(data):
    # Form each attainable endpoint by explicitly completing every day.
    channels = inputs.completion(data)
    table = []
    lo = hi = mass = Fraction()
    for channel in channels:
        s = w = Fraction()
        for coverage, value in channel:
            x = coverage * value if value is not None else Fraction()
            lo += x
            hi += x + (1 - coverage)
            s += x
            w += coverage
        mass += w
        table.append({"coverage": str(w / len(channel)), "observed": str(s / w) if w else None,
                      "evaluable": 5 * w >= 4 * len(channel)})
    n = len(channels) * len(channels[0])
    if mass * 3 < 2 * n:
        status = "unevaluable"
    elif 5 * lo >= 3 * n:
        status = "active"
    elif 5 * hi < 3 * n:
        status = "inactive"
    else:
        status = "unknown"
    return {"channels": table, "coverage": str(mass / n), "observed": str(lo / mass) if mass else None,
            "lower": str(lo / n), "upper": str(hi / n), "width": str((hi - lo) / n),
            "classification": status}


def _thinning(data):
    d, candidates, reference = inputs.thinning(data)
    # Minus the logarithm of the zero-count probability under binomial thinning.
    means = [d * rate - d * rate * (1 - q) for rate, q in candidates]
    return {"poisson_means": list(map(str, means)), "rate_products": [str(x / d) for x in means],
            "compatible": [i for i in range(len(means)) if means[i] == means[reference]]}


def _reserve(data):
    initial, tau, delta, weight, coeff, actions = inputs.reserve(data)
    paths = []
    for replace in (False, True):
        states = [initial]
        for t, a in enumerate(actions, 1):
            x, l, j = states[-1]
            raw = sum(k * y for k, y in zip(coeff, (1, x, l, j)))
            z = sorted((0, raw, 1))[1]
            stock = (initial[2] * (1 - delta)**t if replace else
                     sorted((0, (1 - delta - tau * a) * j + tau * a, 1))[1])
            states.append((z, (1 - weight) * l + weight * z, stock))
        paths.append([list(map(str, row)) for row in states])
    differences = [i for i in range(len(actions) + 1) if paths[0][i][:2] != paths[1][i][:2]]
    return {"baseline": paths[0], "zero": paths[1],
            "first_projected_difference": min(differences, default=None),
            "stock_coefficient_zero": not coeff[3]}


def _device(data):
    joint, kernel = inputs.device(data)
    rows = []
    for law, block in zip(joint, kernel):
        # Reconstruct each joint atom from deterministic coordinate readouts.
        atoms = [(a, b, p) for a, row in enumerate(law) for b, p in enumerate(row)]
        first = [sum(p for a, b, p in atoms if a == i) for i in range(len(law))]
        second = [sum(p for a, b, p in atoms if b == j) for j in range(len(law[0]))]
        marked = [[[str(sum(p * x for a, b, p in atoms if a == i and b == j)) for x in row]
                   for j, row in enumerate(group)] for i, group in enumerate(block)]
        marginal = [sum(p * block[i][j][k] for i, j, p in atoms) for k in range(len(joint))]
        rows.append({"first": list(map(str, first)), "second": list(map(str, second)),
                     "product": all(first[i] * second[j] == p for i, j, p in atoms),
                     "marked": marked, "next": list(map(str, marginal))})
    return {"rows": rows}


def _alpha(data):
    prior, steps, reward = inputs.alpha(data)
    states = range(len(prior))

    def score(law):
        return sum(x * r for x, r in zip(law, reward))

    # Reconstruct the full terminal kernel of every plan from the point starts.
    kernels = [[[Fraction(i == j) for j in states] for i in states]]
    layers = [[{"alpha": list(map(str, reward)), "action": None, "children": []}]]
    for t in reversed(range(len(steps))):
        transition, sensor = steps[t]
        observations = len(sensor[0][0])
        layer, next_kernels = [], []
        for plan in range(len(transition) * len(kernels)**observations):
            a = plan
            children = []
            for _ in range(observations):
                a, child = divmod(a, len(kernels))
                children.insert(0, child)
            law = [[Fraction() for _ in states] for _ in states]
            for i in states:
                for z, p in enumerate(transition[a][i]):
                    for o, w in enumerate(sensor[a][z]):
                        if p and w:
                            for final, q in enumerate(kernels[children[o]][z]):
                                law[i][final] += p * w * q
            layer.append({"action": a, "children": children, "alpha": [str(score(row)) for row in law]})
            next_kernels.append(law)
        layers.append(layer)
        kernels = next_kernels
    terminals = [[sum(prior[i] * kernel[i][j] for i in states) for j in states] for kernel in kernels]
    values = list(map(score, terminals))
    best = max(values)
    ids = [i for i in range(len(values)) if values[i] == best]

    # Push unconditional endpoint mass forward under the selected plan.
    trace = []
    frontier = [((), ids[0], prior)]
    for level in reversed(layers):
        following = []
        for word, index, weights in frontier:
            node = level[index]
            a, mass = node["action"], sum(weights)
            branches = None
            if a is not None:
                transition, sensor = steps[len(word)]
                branches = [] if mass else None
                for o, child in enumerate(node["children"]):
                    row = [sum(weights[i] * transition[a][i][j] * sensor[a][j][o] for i in states)
                           for j in states]
                    if mass:
                        branches.append(str(sum(row) / mass))
                    following.append((word + (o,), child, row))
            trace.append({"observations": list(word), "plan": index, "action": a, "mass": str(mass),
                          "posterior": [str(w / mass) for w in weights] if mass else None,
                          "branches": branches})
        frontier = following
    trace.sort(key=lambda item: item["observations"])
    return {"layers": layers, "maximizers": ids, "selected": ids[0], "value": str(best),
            "terminal_law": list(map(str, terminals[ids[0]])), "trace": trace}


def verify(operation: str, subject: dict, result: dict) -> bool:
    checks = {"belief_alpha": _alpha, "mediated_actions": _device,
              "legal_fibres": _fibres, "autonomous_keys": _autonomous, "word_filter": _word,
              "finite_mediation": _mediation, "joint_response": _joint,
              "completion_bounds": _completion, "poisson_thinning": _thinning, "reserve_lag": _reserve}
    return type(operation) is str and operation in checks and _equal(checks[operation](subject), result)
