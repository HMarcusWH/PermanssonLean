"""Small exact controlled Markov models. All indices are zero-based."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product, combinations

from ..engines.occupation import bottom_classes
from ..engines.rational_linear import solve_unique
from .control_common import parse, require


OPERATIONS = {
    "matrix_lift": ("Realize a finite kernel by action selection and a fixed copying world.",
                    ["17.1", "20.3"]),
    "infinite_safety": ("Maximize survival forever with one stationary witness at all starts.", ["19.4"]),
    "monitor_control": ("Optimize a finite chronological monitor and recover its occupancy flow.",
                        ["17.2", "19.1", "J.1", "J.2"]),
    "history_control": ("Evaluate a schedule or randomized history policy against the monitor optimum.",
                        ["17.1", "17.2", "19.1", "J.1"]),
    "eligible_menu": ("Check opposing-class reachability and eventual Boolean margins for a frozen menu.",
                      ["20.1", "20.3"]),
    "phase_blind": ("Compare deterministic stationary class scores with and without a key restriction.",
                    ["20.2", "21.1", "21.2", "21.3"]),
    "countable_control": ("Bound a finite-horizon terminal supremum with explicit action-tail assumptions.",
                          ["17.2", "18.2"]),
    "patch_regroup": ("Evaluate admitted row patches, interactions and minimality before and after grouping.",
                      ["11.1", "11.3", "11.4", "11.5", "11.6"]),
}

# One physical coordinate, one static strategic coordinate, action = next state.
EXAMPLES = {
    "matrix_lift": {"kernel": [["1/3", "2/3"], ["1", "0"]]},
    "infinite_safety": {
        "rows": [[["1/2", "1/4", "1/4"], ["0", "2/3", "1/3"]],
                 [["0", "1", "0"], None], [["1", "0", "0"], None]],
        "safe": [0, 1], "start": ["1", "0", "0"]},
    "monitor_control": {
        "rows": [[["1", "0"], ["0", "1"]], [["1", "0"], None]],
        "start": ["1", "0"], "horizon": 2,
        "objective": {"kind": "custom", "initial": [0, 1],
                      "updates": [[[[[0, 1], [1, 0]], [[0, 0], [1, 0]]],
                                   [[[1, 0], [0, 1]], [[0, 1], [0, 1]]]],
                                  [[[[0, 1], [1, 1]], [[1, 0], [0, 1]]],
                                   [[[1, 1], [0, 0]], [[1, 0], [1, 0]]]]],
                      "reward": [["-1", "2"], ["1", "0"]]}},
    "history_control": {
        "rows": [[["1", "0"], ["0", "1"]], [["1", "0"], None]],
        "start": ["1", "0"], "horizon": 2,
        "objective": {"kind": "first_entry", "target": [0], "dwell": 1, "danger": []},
        "policy": {"kind": "history", "choices": [
            {"history": [0], "weights": ["1/3", "2/3"]},
            {"history": [0, 0, 0], "weights": ["1", "0"]},
            {"history": [0, 1, 1], "weights": ["1", "0"]}]}},
    "eligible_menu": {
        "baseline": [["1", "0", "0"], ["1", "0", "0"], ["0", "0", "1"]],
        "members": [[["1", "0", "0"], ["0", "0", "1"], ["0", "0", "1"]],
                    [["0", "1", "0"], ["1/2", "0", "1/2"], ["0", "0", "1"]]],
        "comparison": [0, 1], "descriptor": [True, True, False], "target_true": "1",
        "start": ["1/2", "1/2", "0"], "horizon": 3},
    "phase_blind": {
        "rows": [[["0", "0", "1", "0", "0", "0"], ["0", "0", "0", "1", "0", "0"]],
                 [["0", "0", "1", "0", "0", "0"], ["0", "0", "0", "1", "0", "0"]],
                 [["0", "0", "0", "0", "1", "0"], ["0", "0", "0", "0", "0", "1"]],
                 [["0", "0", "0", "0", "1", "0"], ["0", "0", "0", "0", "0", "1"]],
                 [["1", "0", "0", "0", "0", "0"], ["0", "1", "0", "0", "0", "0"]],
                 [["1", "0", "0", "0", "0", "0"], ["0", "1", "0", "0", "0", "0"]]],
        "start": ["1", "0", "0", "0", "0", "0"], "keys": [0, 1, 0, 1, 0, 1],
        "descriptor": [False, True, False, True, False, True]},
    "countable_control": {
        "rows": [[["1/2", "1/2"]], [["0", "1"]]], "start": ["1", "0"],
        "horizon": 1, "terminal": ["0", "1"], "threshold": "3/4",
        "tail": {"kind": "approach", "limit": [["0", "1"], ["0", "1"]]}},
    "patch_regroup": {
        "baseline": [["1", "0", "0"], ["1", "0", "0"], ["0", "0", "1"]],
        "patches": [[{"state": 0, "row": ["0", "1", "0"]}],
                    [{"state": 1, "row": ["0", "0", "1"]}]],
        "groups": [0, 0], "fine": [[], [0], [1], [0, 1]], "coarse": [[], [0]],
        "comparison": [0, 1], "horizon": 2, "scores": [["0", "0", "1"], ["1", "0", "0"]]},
}


def _dot(row, v):
    return sum((p * x for p, x in zip(row, v)), Q())


def _texts(v):
    return [str(x) for x in v]


def _harmonic(K, boundary):
    """Dirichlet problem once every closed class has prescribed values."""
    interior = [i for i in range(len(K)) if i not in boundary]
    matrix = [[int(i == j) - K[i][j] for j in interior] for i in interior]
    rhs = [sum(K[i][j] * v for j, v in boundary.items()) for i in interior]
    values = {**boundary, **dict(zip(interior, solve_unique(matrix, rhs)))}
    return tuple(values[i] for i in range(len(K)))


def _lift(K):
    labels = [f"y{i}" for i in range(len(K))]
    return {
        "format": "Permansson.App.FiniteStrategicWorld.v1",
        "states": {"strategic": ["unit"], "world": labels, "actions": labels},
        "feasible": [{"s": "unit", "x": x, "actions": labels} for x in labels],
        "alpha": [{"s": "unit", "x": x, "weights": dict(zip(labels, _texts(row)))}
                  for x, row in zip(labels, K)],
        "P": [{"s": "unit", "x": x, "a": a, "weights": {z: str(int(a == z)) for z in labels}}
              for x, a in product(labels, repeat=2)],
        "U": [{"s": "unit", "x": x, "a": a, "xp": z, "weights": {"unit": "1"}}
              for x, a, z in product(labels, repeat=3)],
    }


def _safety(d):
    core = set(d.safe)

    def stays(i, a):
        return sum(d.rows[i][a][j] for j in core) == 1

    while True:
        smaller = {i for i in core if any(stays(i, a) for a in d.legal[i])}
        if smaller == core:
            break
        core = smaller
    # No stationary policy can close a nonempty subset of the remaining interior.
    boundary = {i: Q(i in core) for i in range(d.n) if i in core or i not in d.safe}
    pi = [next(a for a in acts if i not in core or stays(i, a)) for i, acts in enumerate(d.legal)]
    for _ in range(1024):
        v = _harmonic([d.rows[i][a] for i, a in enumerate(pi)], boundary)
        changed = False
        for i in d.safe:
            best = max(d.legal[i], key=lambda a: _dot(d.rows[i][a], v))
            if _dot(d.rows[i][best], v) > v[i]:
                changed = True
                pi[i] = best
        if not changed:
            return {"core": sorted(core), "policy": pi, "values": _texts(v),
                    "value": str(_dot(d.start, v))}
    raise ValueError("stationary improvement exhausted policy budget")


def _event(d, K):
    classes = bottom_classes(K)
    good = [all(d.desc[i] for i in c) for c in classes]
    v = _harmonic(K, {i: Q(g) for c, g in zip(classes, good) for i in c})
    # Forward propagation of the residual mass stopped on class entry.
    weights = [_harmonic(K, {i: Q(i in goal) for c in classes for i in c}) for goal in classes]
    stopped = [Q()] * len(classes)
    hit = []
    mass = d.start
    lower = upper_loss = Q()
    intervals = []
    for _ in range(d.horizon + 1):
        active = list(mass)
        for ci, (c, g) in enumerate(zip(classes, good)):
            for i in c:
                stopped[ci] += mass[i]
                if g:
                    lower += mass[i]
                else:
                    upper_loss += mass[i]
                active[i] = Q()
        hit.append(_texts(stopped))
        intervals.append([str(lower), str(1 - upper_loss)])
        mass = [_dot(active, col) for col in zip(*K)]
    return v, {"classes": [list(c) for c in classes], "event": _texts(v),
               "class_weights": [_texts(w) for w in weights], "stopped_class_mass": hit,
               "mixture": str(_dot(d.start, v)), "stopping_bounds": intervals}


def _menu(d):
    base, baseline = _event(d, d.base)
    eligible, members, margins = [], [], []
    for j, K in enumerate(d.members):
        v, entry = _event(d, K)
        opposing = [1 - v[i] if d.target_true == 1 else v[i] for i in d.comparison]
        failed = [i for i, p in zip(d.comparison, opposing) if not p]
        if not failed:
            eligible.append(j)
        effects = [abs(base[i] - v[i]) for i in d.comparison]
        margins.append(min(effects))
        members.append(dict(entry, opposing_mass=_texts(opposing), failed_starts=failed,
                            effects=_texts(effects), margin=str(min(effects))))
    return {"baseline": baseline, "members": members, "eligible": eligible,
            "maximizers": [i for i, x in enumerate(margins) if x == max(margins)],
            "eligible_maximizers": [i for i in eligible if margins[i] == max(margins[j] for j in eligible)]}


def _phase(d):
    scores, restricted, records = [], [], []
    for pi in product(*d.legal):
        K = [d.rows[i][a] for i, a in enumerate(pi)]
        boundary, classes = {}, []
        for c in bottom_classes(K):
            A = [[int(i == j) - K[j][i] for j in c] for i in c]
            A[-1] = [1] * len(c)
            law = solve_unique(A, [0] * (len(c) - 1) + [1])
            p = sum(w for w, y in zip(law, c) if d.desc[y])
            boundary.update(dict.fromkeys(c, 1 - abs(p - Q(2, 3))))
            classes.append({"states": list(c), "law": _texts(law)})
        v = _harmonic(K, boundary)
        scores.append(_dot(d.start, v))
        if len(set(zip(d.keys, pi))) == len(set(d.keys)):
            restricted.append(len(records))
        records.append({"policy": list(pi), "classes": classes, "scores": _texts(v),
                        "value": str(scores[-1])})

    def solution(ids):
        if not ids:
            return None
        best = max(scores[j] for j in ids)
        return {"value": str(best), "winners": [j for j in ids if scores[j] == best]}

    return {"policies": records, "blind_indices": restricted, "full": solution(range(len(records))),
            "blind": solution(restricted),
            "gap": str(max(scores) - max(scores[j] for j in restricted)) if restricted else None}


def _read_state(d, m, z):
    # Event codes are 0 (waiting), 1..dwell (active), dwell+1 (won), dwell+2 (lost).
    if m > d.dwell:
        return m
    if z in d.danger or (m and d.kind == "first_entry" and z not in d.target):
        return d.dwell + 2
    return m + 1 if z in d.target else 0


def _begin(d, y):
    return d.initial[y] if d.kind == "custom" else _read_state(d, 0, y)


def _step(d, t, y, m, a, z):
    return d.updates[t][m][y][a][z] if d.kind == "custom" else _read_state(d, m, z)


def _pay(d, y, m):
    return d.reward[y][m] if d.kind == "custom" else Q(m == d.dwell + 1)


def _roll(d):
    # Only the current and next value layers live across iterations.
    cells = tuple(product(range(d.n), range(d.m)))
    V = {(y, m): _pay(d, y, m) for y, m in cells}
    actions = []
    for t in reversed(range(d.horizon)):
        scores = {}
        selectors = [[0] * d.m for _ in range(d.n)]
        for y, m in cells:
            options = {a: sum(p * V[z, _step(d, t, y, m, a, z)]
                              for z, p in enumerate(d.rows[y][a]) if p)
                       for a in d.legal[y]}
            a = max(options, key=options.get)
            selectors[y][m] = a
            scores[y, m] = options[a]
        actions.append(selectors)
        V = scores
    return list(reversed(actions)), [V[y, _begin(d, y)] for y in range(d.n)]


def _flow(d, policy):
    # Aggregate selected Markov feedback. For supplied behavioral policies
    # keep the entire alternating word until the final marginal is taken.
    supplied = policy is None
    mass = {((y,) if supplied else (), y, _begin(d, y), y in d.danger): w
            for y, w in enumerate(d.start) if w}
    prefixes, earnings = {}, defaultdict(Q)
    controls, states = [], []
    for t in range(d.horizon + 1):
        next_mass = defaultdict(Q)
        x = [Q()] * d.n
        actions = [[Q()] * d.k for _ in x]
        for (h, y, m, risk), w in mass.items():
            x[y] += w
            if t == d.horizon:
                continue
            if supplied:
                require(len(prefixes) < 1024, "over 1024 live decision histories")
                prefixes[h] = w
                if d.histories is None:
                    row = d.schedule[t][y]
                else:
                    require(h in d.histories, "missing reachable history")
                    row = d.histories[h]
                choices = enumerate(row)
            else:
                choices = [(policy[t][y][m], Q(1))]
            for a, p in choices:
                if not p:
                    continue
                actions[y][a] += w * p
                for z, q in enumerate(d.rows[y][a]):
                    if q:
                        key = (h + (a, z) if supplied else (), z,
                               _step(d, t, y, m, a, z), risk or z in d.danger)
                        next_mass[key] += w * p * q
                        require(len(next_mass) <= 4096, "over 4096 histories in one layer")
        states.append(_texts(x))
        if t < d.horizon:
            controls.append([_texts(row) for row in actions])
            mass = next_mass
    if supplied and d.histories is not None:
        require(d.histories.keys() == prefixes.keys(), "extraneous policy choices")
    terminal = [[Q()] * d.m for _ in range(d.n)]
    danger = value = Q()
    for (h, y, m, risk), w in mass.items():
        terminal[y][m] += w
        danger += w * risk
        reward = w * _pay(d, y, m)
        value += reward
        if supplied:
            for t in range(d.horizon):
                earnings[h[:2*t+1]] += reward
    data = {"states": states, "controls": controls, "terminal": [_texts(r) for r in terminal],
            "ever_danger": str(danger), "value": str(value)}
    if supplied:
        data["continuations"] = [{"history": list(h), "mass": str(w), "value": str(earnings[h]/w)}
                                 for h, w in sorted(prefixes.items())]
    return data


def _monitor(d, compare):
    pi, v = _roll(d)
    selected = _flow(d, pi)
    require(str(_dot(d.start, v)) == selected["value"], "forward and backward values differ")
    out = {"policy": pi, "values": _texts(v), "selected": selected}
    if compare:
        supplied = _flow(d, None)
        out.update(supplied=supplied, regret=str(_dot(d.start, v) - Q(supplied["value"])))
    return out


def _threshold_witness(d, supremum, policy):
    # Every substitution loses at most the terminal span divided by D.
    span = max(d.terminal) - min(d.terminal)
    D = max(2, 1 + (d.horizon * span) // (supremum - d.threshold))
    value = d.terminal
    for stage in reversed(policy):
        actual = []
        for i, a in enumerate(stage):
            if a == d.k:
                first = d.rows[i][d.legal[i][0]]
                actual.append((_dot(first, value) + (D-1)*_dot(d.limit[i], value)) / D)
            else:
                actual.append(_dot(d.rows[i][a], value))
        value = actual
    payoff = _dot(d.start, value)
    require(payoff > d.threshold, "insufficient finite threshold witness")
    return {"tail_index": str(D-2), "policy": policy, "value": str(payoff)}


def _countable(d):
    lo = hi = d.terminal
    attained = [True] * d.n
    actions = []
    layers, limit_policy = [], []
    for _ in range(d.horizon):
        ideal = []
        lower, upper, choices, exact = [], [], [], []
        for i, controls in enumerate(d.legal):
            scores = {a: _dot(d.rows[i][a], lo) for a in controls}
            choices.append(max(scores, key=scores.get))
            lower.append(max(scores.values()))
            q = {a: _dot(d.rows[i][a], hi) for a in controls}
            if d.kind == "tv_cover":
                upper.append(min(max(hi), max(q.values()) + d.radius[i] * (max(hi) - min(hi))))
            else:
                limit_value = _dot(d.limit[i], hi)
                ideal.append(d.k if limit_value > max(q.values()) else max(q, key=q.get))
                upper.append(max(max(q.values()), limit_value))
                # A finite tail term is a strict mixture with the first listed row.
                # If it attains, that listed row also attains at every positive successor.
                exact.append(any(q[a] == upper[-1] and all(ok or not p for ok, p in
                                 zip(attained, d.rows[i][a])) for a in controls))
        lo, hi, attained = lower, upper, exact
        actions.append(choices)
        limit_policy.append(ideal)
        layers.append({"lower": _texts(lo), "upper": _texts(hi)})
    lower, upper = _dot(d.start, lo), _dot(d.start, hi)
    exact = d.kind == "approach"
    decision = "above" if (upper if exact else lower) > d.threshold else (
        "at_most" if upper <= d.threshold else "unresolved")
    witness = None
    if exact and lower <= d.threshold < upper:
        witness = _threshold_witness(d, upper, list(reversed(limit_policy)))
    return {"policy": list(reversed(actions)), "by_remaining": layers, "above_witness": witness,
            "listed_value": str(lower), "upper": str(upper), "loss_bound": str(upper - lower),
            "basis": "analytic_limit" if exact else "conditional_tv_cover",
            "attained": all(ok or not w for ok, w in zip(attained, d.start)) if exact else None,
            "supremum_decision": decision}


def _regroup(d):
    # Both grammars act on the same row bank. Compare only physically admitted lifts.
    def expand(block):
        return tuple(i for i, group in enumerate(d.groups) if group in block)

    image = [expand(block) for block in d.coarse]
    require(all(b in d.fine for b in image), "coarse block expands to a forbidden fine block")
    paths = {}
    for block in d.fine:
        K = list(d.base)
        for i in block:
            for y, row in d.patches[i].items():
                K[y] = row
        values = d.scores
        for _ in range(d.horizon):
            values = [[_dot(row, score) for row in K] for score in values]
        paths[block] = [tuple(col[y] for col in values) for y in d.comparison]

    def distance(b, c):
        return [max(abs(x - y) for x, y in zip(v, w)) for v, w in zip(paths[b], paths[c])]

    def analyze(blocks):
        effects = {b: distance((), b) for b in blocks}
        positive = [b for b in blocks if min(effects[b]) > 0]
        minimal = [b for b in positive if not any(set(c) < set(b) for c in positive)]
        return {
            "minimal": [blocks.index(b) for b in minimal],
            "least": blocks.index(minimal[0]) if len(minimal) == 1 else None,
            "margins": [str(min(effects[b])) for b in blocks],
        }

    # Higher differences require every corner. Never run a missing block.
    higher = []
    for i, block in enumerate(d.fine):
        if len(block) < 3 or 2 ** len(block) > len(paths):
            continue
        subsets = [s for k in range(len(block)+1) for s in combinations(block, k)]
        if all(s in paths for s in subsets):
            coeff = [(-1) ** (len(block)-len(s)) for s in subsets]
            diff = [[_dot(coeff, col) for col in zip(*point)] for point in
                    zip(*(paths[s] for s in subsets))]
            higher.append({"block": i, "interaction": [_texts(row) for row in diff]})
    contrasts = []
    for a, b in combinations(range(len(d.patches)), 2):
        corners = [(), (a,), (b,), (a, b)]
        if all(c in paths for c in corners):
            interaction = [[x - y - z + w for x, y, z, w in zip(*vectors)]
                           for vectors in zip(*(paths[c] for c in corners))]
            contrasts.append({"pair": [a, b], "interaction": [_texts(row) for row in interaction],
                              "sup_norm": str(max(abs(x) for row in interaction for x in row)),
                              "conditional": [str(min(distance(c, (a, b)))) for c in [(a,), (b,)]]})
    return {"fine": analyze(d.fine), "coarse": analyze(image),
            "values": [[_texts(row) for row in paths[b]] for b in d.fine],
            "lifts": [d.fine.index(b) for b in image],
            "missing_lower": [[j for j, c in enumerate(d.fine) if set(c) < set(b) and c not in image]
                              for b in image],
            "contrasts": contrasts, "higher": higher}


def compute(operation: str, subject: dict) -> dict:
    d = parse(operation, subject)
    if operation in ("monitor_control", "history_control"):
        return _monitor(d, operation == "history_control")
    return {"matrix_lift": _lift, "infinite_safety": _safety, "eligible_menu": _menu, "phase_blind": _phase,
            "countable_control": _countable, "patch_regroup": _regroup}[operation](d)
