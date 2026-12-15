"""Independent equation, support-graph and trace checks for control results."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

from ..errors import AppError
from ..finite_world import exact_result, induced_kernel, parse_finite_world
from .control_common import fields, index, parse, require, size


def _equal(a, b):
    # Reject bool/int and tuple/list substitutions even at nested leaves.
    if type(a) is not type(b):
        return False
    if type(b) is list:
        return len(a) == len(b) and all(_equal(x, y) for x, y in zip(a, b))
    if type(b) is dict:
        return a.keys() == b.keys() and all(_equal(a[k], b[k]) for k in b)
    return a == b


def _eq(a, b):
    require(_equal(a, b), "control evidence mismatch")


def _expect(law, vals):
    return sum((law[i] * vals[i] for i in range(len(law))), Q())


def _numbers(row, n):
    return [exact_result(x, probability=True) for x in size(row, n)]


def _lift(K, o):
    model = parse_finite_world(o)
    labels = tuple(f"y{i}" for i in range(len(K)))
    require(model.strategic == ("unit",) and model.world == model.actions == labels, "wrong lift")
    require(all(row == labels for row in model.feasible.values()), "lift requires every action")
    require(all(p[labels.index(a)] == 1 for (_, _, a), p in model.P.items()), "world must copy action")
    require(induced_kernel(model) == K, "matrix round trip failed")
    _eq(o, model.canonical_data())


def _safety(d, o):
    fields(o, "core policy values value")
    v = _numbers(o["values"], d.n)
    pi = size(o["policy"], d.n)
    ones = [i for i in range(d.n) if v[i] == 1]
    _eq(o["core"], ones)
    _eq(o["value"], str(_expect(d.start, v)))
    for i, a in enumerate(pi):
        require(index(a, d.k) in d.legal[i], "illegal safety witness")
        if i not in d.safe:
            require(v[i] == 0, "unsafe time zero")
            continue
        require(_expect(d.rows[i][a], v) == v[i] and
                all(_expect(d.rows[i][b], v) <= v[i] for b in d.legal[i]), "Bellman residual")
    # Reject smaller fixed points. Every remaining safe state must be forced
    # to leak under every local choice in finitely many elimination rounds.
    remaining = set(d.safe).difference(ones)
    while remaining:
        remove = next((i for i in remaining if all(
            any(p and j not in remaining for j, p in enumerate(d.rows[i][a]))
            for a in d.legal[i])), None)
        require(remove is not None, "unreported invariant component")
        remaining.remove(remove)


def _closed(K):
    # Reachability by transitive closure, independent of the SCC producer.
    reach = [{i} | {j for j, p in enumerate(row) if p} for i, row in enumerate(K)]
    for j in range(len(K)):
        for row in reach:
            if j in row:
                row.update(reach[j])
    classes = sorted({tuple(sorted(s)) for s in reach if all(reach[j] == s for j in s)})
    return classes, reach


def _event(d, K, result):
    classes, reach = _closed(K)
    _eq(result["classes"], [list(c) for c in classes])
    v = _numbers(result["event"], d.n)
    good = {i for c in classes if all(d.desc[j] for j in c) for i in c}
    closed = {i for c in classes for i in c}
    hits = size(result["stopped_class_mass"], d.horizon+1)
    weights = size(result["class_weights"], len(classes))
    for j, c in enumerate(classes):
        w = _numbers(weights[j], d.n)
        require(all(w[i] == int(i in c) for i in closed) and
                all(_expect(row, w) == x for row, x in zip(K, w)), "incorrect absorption weights")
        reached = [Q(i in c) for i in range(d.n)]
        for hit in hits:
            _eq(size(hit, len(classes))[j], str(_expect(d.start, reached)))
            reached = [_expect(row, reached) for row in K]
    require(all(v[i] == int(i in good) for i in closed) and
            all(_expect(row, v) == x for row, x in zip(K, v)), "invalid event values")
    _eq(result["mixture"], str(_expect(d.start, v)))
    # Backward finite-horizon bounds from the extremal transient values.
    low = [Q(i in good) for i in range(d.n)]
    high = [Q(i in good or i not in closed) for i in range(d.n)]
    bounds = []
    for _ in range(d.horizon + 1):
        bounds.append([str(_expect(d.start, low)), str(_expect(d.start, high))])
        low = [_expect(row, low) for row in K]
        high = [_expect(row, high) for row in K]
    _eq(result["stopping_bounds"], bounds)
    opposite = closed - good if d.target_true == 1 else good
    return v, [i for i in d.comparison if reach[i].isdisjoint(opposite)]


def _winners(scores, domain):
    if not domain:
        return []
    best = max(scores[i] for i in domain)
    return [i for i in domain if scores[i] == best]


def _menu(d, o):
    fields(o, "baseline members eligible maximizers eligible_maximizers")
    names = "classes event mixture stopping_bounds class_weights stopped_class_mass"
    fields(o["baseline"], names)
    ref, _ = _event(d, d.base, o["baseline"])
    eligible, margins = [], []
    for i, (K, record) in enumerate(zip(d.members, size(o["members"], len(d.members)))):
        fields(record, names + " opposing_mass failed_starts effects margin")
        v, failed = _event(d, K, record)
        _eq(record["failed_starts"], failed)
        _eq(record["opposing_mass"], [str(1-v[y] if d.target_true == 1 else v[y]) for y in d.comparison])
        diff = [abs(v[y]-ref[y]) for y in d.comparison]
        _eq(record["effects"], list(map(str, diff)))
        _eq(record["margin"], str(min(diff)))
        margins.append(min(diff))
        if not failed:
            eligible.append(i)
    _eq(o["eligible"], eligible)
    _eq(o["maximizers"], _winners(margins, range(len(margins))))
    _eq(o["eligible_maximizers"], _winners(margins, eligible))


def _phase(d, o):
    fields(o, "policies blind_indices full blind gap")
    policies = list(product(*d.legal))
    scores, ids = [], []
    for i, (pi, data) in enumerate(zip(policies, size(o["policies"], len(policies)))):
        fields(data, "policy classes scores value")
        _eq(data["policy"], list(pi))
        if all(d.keys[y] != d.keys[z] or pi[y] == pi[z] for y in range(d.n) for z in range(y)):
            ids.append(i)
        K = [r[a] for r, a in zip(d.rows, pi)]
        classes, _ = _closed(K)
        v = _numbers(data["scores"], d.n)
        for c, cert in zip(classes, size(data["classes"], len(classes))):
            fields(cert, "states law")
            _eq(cert["states"], list(c))
            law = _numbers(cert["law"], len(c))
            require(sum(law) == 1 and min(law) > 0, "invalid invariant row")
            p = _expect(law, [d.desc[j] for j in c])
            for j, w in zip(c, law):
                require(_expect(law, [K[y][j] for y in c]) == w, "stationary residual")
                require(v[j] == 1 - abs(Q(2, 3) - p), "wrong class score")
        require(all(_expect(K[y], v) == v[y] for y in range(d.n)), "harmonic residual")
        scores.append(_expect(d.start, v))
        _eq(data["value"], str(scores[-1]))
    _eq(o["blind_indices"], ids)
    for name, domain in (("full", range(len(scores))), ("blind", ids)):
        ties = _winners(scores, domain)
        _eq(o[name], {"value": str(scores[ties[0]]), "winners": ties} if ties else None)
    _eq(o["gap"], str(max(scores) - max(scores[i] for i in ids)) if ids else None)


def _countable(d, o):
    fields(o, "policy by_remaining listed_value upper loss_bound basis attained supremum_decision above_witness")
    pi = size(o["policy"], d.horizon)
    lower = upper = d.terminal
    ideal = []
    analytic = d.kind == "approach"
    for t, layer in enumerate(size(o["by_remaining"], d.horizon)):
        fields(layer, "lower upper")
        limit_stage = []
        new_lower = list(map(exact_result, size(layer["lower"], d.n)))
        new_upper = list(map(exact_result, size(layer["upper"], d.n)))
        for i, choice in enumerate(size(pi[-t-1], d.n)):
            require(index(choice, d.k) in d.legal[i], "illegal truncation selector")
            for a in d.legal[i]:
                q = _expect(d.rows[i][a], lower)
                require(q <= new_lower[i] and (a != choice or q == new_lower[i]) and
                        (a >= choice or q < new_lower[i]), "wrong finite action")
            options = [_expect(row, upper) for row in d.rows[i] if row]
            if analytic:
                options.append(_expect(d.limit[i], upper))
                controls = d.legal[i] + (d.k,)
                limit_stage.append(controls[options.index(max(options))])
            else:
                radius = d.radius[i] * (max(upper) - min(upper))
                options = [min(max(upper), q + radius) for q in options]
            require(new_upper[i] in options and all(x <= new_upper[i] for x in options),
                    "invalid tail envelope")
        ideal.insert(0, limit_stage)
        lower, upper = new_lower, new_upper
    lo, hi = _expect(d.start, lower), _expect(d.start, upper)
    _eq(o["listed_value"], str(lo))
    _eq(o["upper"], str(hi))
    _eq(o["loss_bound"], str(hi - lo))
    _eq(o["basis"], "analytic_limit" if analytic else "conditional_tv_cover")
    # Every analytic tail row mixes in a listed row with positive weight.
    # An attaining tail policy can therefore be replaced by a listed policy.
    _eq(o["attained"], lo == hi if analytic else None)
    if analytic and lo <= d.threshold < hi:
        witness = o["above_witness"]
        fields(witness, "tail_index policy value")
        _eq(witness["policy"], ideal)
        budget = d.horizon * (max(d.terminal) - min(d.terminal))
        denominator = max(2, 1 + budget // (hi - d.threshold))
        _eq(witness["tail_index"], str(denominator - 2))
        distribution = d.start
        for stage in ideal:
            updated = [Q()] * d.n
            for i, a in enumerate(stage):
                if a == d.k:
                    row = [l + (b-l)/denominator for b, l in
                           zip(d.rows[i][d.legal[i][0]], d.limit[i])]
                else:
                    row = d.rows[i][a]
                for z, p in enumerate(row):
                    updated[z] += distribution[i]*p
            distribution = updated
        actual = _expect(distribution, d.terminal)
        _eq(witness["value"], str(actual))
        require(d.threshold < actual <= hi, "missing strict improvement")
    else:
        _eq(o["above_witness"], None)
    _eq(o["supremum_decision"], "at_most" if hi <= d.threshold else
        "above" if analytic or lo > d.threshold else "unresolved")


def _move(d, t, y, m, a, z):
    if d.kind == "custom":
        return d.updates[t][m][y][a][z]
    if m == d.m-1 or m == d.m-2:
        return m
    if z in d.danger:
        return d.m-1
    if z in d.target:
        return m+1
    return d.m-1 if d.kind == "first_entry" and m > 0 else 0


def _initial(d, i):
    return d.initial[i] if d.kind == "custom" else _move(d, 0, i, 0, 0, i)


def _literal(d, h):
    """Scan complete paths directly, without the dynamic program's event automaton."""
    states = h[::2]
    if d.kind == "custom":
        m = d.initial[states[0]]
        for t, (y, a, z) in enumerate(zip(states, h[1::2], states[1:])):
            m = d.updates[t][m][y][a][z]
        return m
    stop = next((t for t, y in enumerate(states) if y in d.danger), len(states))
    first = next((t for t, y in enumerate(states) if y in d.target), len(states))
    attempts = [first] if d.kind == "first_entry" else range(stop)
    for t in attempts:
        if t+d.dwell < stop and all(y in d.target for y in states[t:t+d.dwell+1]):
            return d.m-2
    if stop < len(states) or (d.kind == "first_entry" and
                               any(y not in d.target for y in states[first:])):
        return d.m-1
    return next((i for i, y in enumerate(reversed(states)) if y not in d.target), len(states))


def _payoff(d, y, m):
    return d.reward[y][m] if d.kind == "custom" else Q(m == d.m-2)


def _flows(d):
    x = [[Q()] * d.n for _ in range(d.horizon+1)]
    u = [[[Q()] * d.k for _ in range(d.n)] for _ in range(d.horizon)]
    terminal = [[Q()] * d.m for _ in range(d.n)]
    return x, u, terminal


def _check_flow(d, supplied, x, u, terminal, danger):
    _eq(supplied["states"], [list(map(str, row)) for row in x])
    _eq(supplied["controls"], [[list(map(str, row)) for row in stage] for stage in u])
    _eq(supplied["terminal"], [list(map(str, row)) for row in terminal])
    _eq(supplied["ever_danger"], str(danger))
    for t, stage in enumerate(u):
        for i in range(d.n):
            require(sum(stage[i]) == x[t][i], "missing action mass")
            following = sum(stage[y][a]*d.rows[y][a][i] for y in range(d.n) for a in d.legal[y])
            require(following == x[t+1][i], "incorrect physical flow")
    require(sum(x[-1]) == 1, "incomplete terminal law")
    total = sum(w*_payoff(d, i, m) for i, row in enumerate(terminal) for m, w in enumerate(row))
    _eq(supplied["value"], str(total))
    return total


def _selected(d, pi, o):
    fields(o, "states controls terminal ever_danger value")
    # Forward probability of the monitor state, and a separate killed flow
    # for the probability of no dangerous visit through the entire horizon.
    x, u, terminal = _flows(d)
    current = {(i, _initial(d, i)): w for i, w in enumerate(d.start)}
    safe = {k: w for k, w in current.items() if k[0] not in d.danger}
    for t, stage in enumerate(pi):
        new, live = defaultdict(Q), defaultdict(Q)
        for (i, m), w in current.items():
            a = stage[i][m]
            x[t][i] += w
            u[t][i][a] += w
            for z, p in enumerate(d.rows[i][a]):
                if p and w:
                    state = (z, _move(d, t, i, m, a, z))
                    new[state] += p*w
                    if z not in d.danger:
                        live[state] += p*safe.get((i, m), Q())
        current, safe = new, live
    for (i, m), w in current.items():
        terminal[i][m] = w
        x[-1][i] += w
    return _check_flow(d, o, x, u, terminal, Q(1) - sum(safe.values()))


def _history(d, o):
    fields(o, "states controls terminal ever_danger value continuations")
    x, u, terminal = _flows(d)
    counts, records = [0] * (d.horizon+1), []
    danger = Q()

    def visit(h, w):
        nonlocal danger
        t, y = len(h)//2, h[-1]
        counts[t] += 1
        require(counts[t] <= 4096, "history layer exceeds bound")
        x[t][y] += w
        if t == d.horizon:
            m = _literal(d, h)
            terminal[y][m] += w
            if any(state in d.danger for state in h[::2]):
                danger += w
            return _payoff(d, y, m)
        require(len(records) < 1024, "over 1024 live decision histories")
        record = {"history": list(h), "mass": str(w)}
        records.append(record)
        row = d.schedule[t][y] if d.histories is None else d.histories[h]
        reward = Q()
        for a in d.legal[y]:
            u[t][y][a] += w * row[a]
            if row[a]:
                for z, p in enumerate(d.rows[y][a]):
                    if p:
                        reward += p*row[a]*visit(h+(a,z), w*p*row[a])
        record["value"] = str(reward)
        return reward

    by_history = sum(w * visit((i,), w) for i, w in enumerate(d.start) if w)
    if d.histories is not None:
        require(len(d.histories) == len(records), "extraneous history choices")
    _eq(o["continuations"], records)
    actual = _check_flow(d, o, x, u, terminal, danger)
    require(actual == by_history, "conditional values do not integrate to terminal reward")
    return actual


def _monitor(d, o, compare):
    fields(o, "policy values selected" + (" supplied regret" if compare else ""))
    pi = size(o["policy"], d.horizon)

    @lru_cache(maxsize=None)
    def value(t, y, m):
        if t == d.horizon:
            return _payoff(d, y, m)
        choice = index(pi[t][y][m], d.k)
        scores = []
        for a in d.legal[y]:
            payoff = sum(p * value(t+1, z, _move(d, t, y, m, a, z))
                         for z, p in enumerate(d.rows[y][a]) if p)
            scores.append((payoff, -a))
        best, neg_control = max(scores)
        require(choice == -neg_control, "nonmaximal selector or incorrect tie")
        return best

    for t, stage in enumerate(pi):
        for i, row in enumerate(size(stage, d.n)):
            for m in range(len(size(row, d.m))):
                value(t, i, m)
    vals = [value(0, i, _initial(d, i)) for i in range(d.n)]
    _eq(o["values"], list(map(str, vals)))
    selected = _selected(d, pi, o["selected"])
    require(selected == _expect(d.start, vals), "selector does not attain the optimum")
    if compare:
        supplied = _history(d, o["supplied"])
        require(supplied <= selected, "policy exceeds optimum")
        _eq(o["regret"], str(selected - supplied))


def _regroup(d, o):
    fields(o, "fine coarse values lifts missing_lower contrasts higher")
    groups = [{i for i, g in enumerate(d.groups) if g == j} for j in range(max(d.groups)+1)]
    lifts = []
    for block in d.coarse:
        expanded = set().union(*(groups[i] for i in block))
        lifts.append(d.fine.index(tuple(sorted(expanded))))
    _eq(o["lifts"], lifts)
    _eq(o["missing_lower"], [[j for j, b in enumerate(d.fine)
                              if j not in lifts and set(b) < set(d.fine[i])] for i in lifts])
    results = []
    for block, shown in zip(d.fine, size(o["values"], len(d.fine))):
        points = []
        for y in d.comparison:
            law = [Q(i == y) for i in range(d.n)]
            for _ in range(d.horizon):
                following = [Q()] * d.n
                for i, w in enumerate(law):
                    if w:
                        row = next((d.patches[b][i] for b in block if i in d.patches[b]), d.base[i])
                        for j, p in enumerate(row):
                            following[j] += p*w
                law = following
            points.append([_expect(law, col) for col in d.scores])
        _eq(shown, [list(map(str, row)) for row in points])
        results.append(points)

    def norm(a, b):
        return max(abs(u-v) for u, v in zip(a, b))

    def margin(i, j):
        return min(norm(a, b) for a, b in zip(results[i], results[j]))

    for label, blocks, ids in (("fine", d.fine, range(len(d.fine))), ("coarse", d.coarse, lifts)):
        gamma = [margin(0, j) for j in ids]
        pos = [i for i, v in enumerate(gamma) if v]
        mins = [i for i in pos if all(not set(blocks[j]) < set(blocks[i]) for j in pos)]
        least = next((i for i in pos if all(set(blocks[i]) <= set(blocks[j]) for j in pos)), None)
        _eq(o[label], {"minimal": mins, "least": least, "margins": list(map(str, gamma))})
    contrasts = []
    for a, b in sorted(block for block in d.fine if len(block) == 2):
        if (a,) not in d.fine or (b,) not in d.fine:
            continue
        i, j, k = map(d.fine.index, ((a,), (b,), (a,b)))
        vectors = [[(joint-left)-(right-base) for base, left, right, joint in zip(*point)]
                   for point in zip(results[0], results[i], results[j], results[k])]
        contrasts.append({"pair": [a,b], "interaction": [list(map(str, v)) for v in vectors],
                          "sup_norm": str(max(max(map(abs, v)) for v in vectors)),
                          "conditional": [str(margin(k, i)), str(margin(k, j))]})
    _eq(o["contrasts"], contrasts)
    higher = []
    for i, block in enumerate(d.fine):
        lower = [j for j, b in enumerate(d.fine) if set(b) <= set(block)]
        if len(block) < 3 or len(lower) < 2 ** len(block):
            continue
        # Apply successive first differences instead of the alternating sum.
        samples = {d.fine[j]: results[j] for j in lower}
        for a in block:
            samples = {b: [[x-y for x, y in zip(v, w)] for v, w in
                           zip(samples[tuple(sorted((*b, a)))], samples[b])]
                       for b in samples if a not in b}
        higher.append({"block": i, "interaction": [list(map(str, row)) for row in samples[()]]})
    _eq(o["higher"], higher)


def verify(operation: str, subject: dict, result: dict) -> bool:
    try:
        d = parse(operation, subject)
        if operation in ("monitor_control", "history_control"):
            _monitor(d, result, operation == "history_control")
        else:
            {"matrix_lift": _lift, "infinite_safety": _safety, "eligible_menu": _menu, "phase_blind": _phase,
             "countable_control": _countable, "patch_regroup": _regroup}[operation](d, result)
        return True
    except (ValueError, KeyError, TypeError, IndexError, AppError):
        return False
