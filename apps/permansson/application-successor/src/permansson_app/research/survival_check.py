"""Independent path, harmonic and renewal checks. No elimination or producer calls."""
from fractions import Fraction
from math import factorial

from ..errors import AppError
from ..finite_world import exact_result
from .survival_common import parse


def _same(got, expected):
    if isinstance(expected, Fraction):
        return type(got) is str and got == str(expected)
    if type(got) is not type(expected):
        return False
    if type(expected) is dict:
        return got.keys() == expected.keys() and all(_same(got[k], v) for k, v in expected.items())
    if type(expected) is list:
        return len(got) == len(expected) and all(_same(a, b) for a, b in zip(got, expected))
    return got == expected


def _require(test):
    if not test:
        raise ValueError("Invalid survival witness")


def _number(x):
    _require(type(x) is str and len(x) <= 1024)
    return exact_result(x)


def _vector(x, n):
    _require(type(x) is list and len(x) == n)
    return list(map(_number, x))


def _normalize(v):
    total = sum(v)
    return None if total == 0 else [p / total for p in v]


def _backward(initial, matrices):
    """Propagate each terminal indicator back to the initial states."""
    states = range(len(initial))
    answer = []
    for end in states:
        f = [Fraction(i == end) for i in states]
        for kernel in reversed(matrices):
            f = [sum(row[j] * f[j] for j in states) for row in kernel]
        answer.append(sum(initial[i] * f[i] for i in states))
    return answer


def _finite(d):
    k, mu, region = d["kernel"], d["initial"], d["region"]
    states = range(len(k))
    survival, conditional, events = [Fraction(1)], [mu], []
    # Rows of q^(t-1) K distinguish final states inside (live)
    # and outside (first exit on exactly this step).
    per_start = [Fraction(1)] * len(region)
    rows = k
    for t in range(d["horizon"]):
        if t:
            rows = [[sum(k[i][s] * rows[s][j] for s in region) for j in states] for i in states]
        per_start = [sum(rows[i][j] for j in region) for i in region]
        joint = [sum(mu[i] * rows[i][j] for i in region) for j in states]
        live = [x if j in region else Fraction(0) for j, x in enumerate(joint)]
        events.append([x - p for x, p in zip(joint, live)])
        conditional.append(_normalize(live))
        survival.append(survival[-1] - sum(events[-1]))
        _require(sum(live) == survival[-1])
    exits = [sum((event[j] for event in events), Fraction(0)) for j in states]
    return dict(survival=survival, conditional=conditional, step_exit=events, finite_exit=exits), per_start


def _classes(k):
    states = range(len(k))
    # A recurrent state reaches only states that can return to it.
    reach = [{i} | {j for j in states if k[i][j]} for i in states]
    for j in states:
        for i in states:
            if j in reach[i]:
                reach[i].update(reach[j])
    recurrent = [i for i in states if all(i in reach[j] for j in reach[i])]
    classes = sorted({tuple(sorted(reach[i])) for i in recurrent})
    return reach, recurrent, classes


def _entry(d, result):
    k, horizon = d["kernel"], d["horizon"]
    states = range(len(k))
    _, recurrent, classes = _classes(k)
    rows = [[Fraction(i == j) for j in states] for i in states]
    block = None
    for t in range(max(horizon, len(k)) + 1):
        inside = [sum(row[j] for j in recurrent) for row in rows]
        if t and block is None and min(inside) > 0:
            block, entry = t, inside
        if t == horizon:
            outside = 1 - sum(x * y for x, y in zip(d["initial"], inside))
        rows = [[sum(row[i] * k[i][j] for i in states) for j in states] for row in rows]
    epsilon = min(entry)
    bound = (1 - epsilon) ** (horizon // block)
    _require(outside <= bound)
    return dict(classes=[list(c) for c in classes], block=block, entry=entry,
                epsilon=epsilon, outside_mass=outside, tail_bound=bound)


def _qsd(d, result):
    finite, starts = _finite(d)
    mu, region, t = d["initial"], d["region"], d["theta"]
    next_law = _backward(mu, [d["kernel"]])
    residual = [x - t * mu[j] if j in region else Fraction(0) for j, x in enumerate(next_law)]
    valid = t != 0 and all(x == 0 for x in residual)
    persistent = all(1 - x <= d["eta"] for x in starts)
    geometric = None
    if valid:
        a = [Fraction(0) if j in region else x for j, x in enumerate(next_law)]
        _require(sum(a) == 1 - t)
        for n, x in enumerate(finite["survival"]):
            _require(x == t ** n and finite["conditional"][n] == mu)
            if n:
                _require(finite["step_exit"][n - 1] == [t ** (n - 1) * y for y in a])
        destination = _normalize(a)
        geometric = dict(mean_steps="infinity" if t == 1 else 1 / sum(a),
                         eventual_exit=destination or a, destination=destination)
    return dict(**finite, qsd=valid, eigen_residual=residual, start_survival=starts,
                persistent=persistent, qsd_quasi_regime=valid and persistent, geometric=geometric)


def _route_witness(k, group, witness):
    # The harmonic equations alone allow spurious mass in a closed class.
    # Impose the zero boundary wherever no positive path reaches the complement.
    states = range(len(k))
    reachable = set(states) - set(group)
    for _ in group:
        reachable |= {i for i in group if any(k[i][j] for j in reachable)}
    _require(type(witness) is list and len(witness) == len(group))
    rows = {i: _vector(v, len(k)) for i, v in zip(group, witness)}
    for i, row in rows.items():
        _require(min(row) >= 0 and sum(row) <= 1)
        if i not in reachable:
            _require(not any(row))
        for j in states:
            forced = k[i][j] if j not in group else 0
            _require(row[j] == forced + sum(k[i][s] * rows[s][j] for s in group))
    return rows


def _lifetime(d, result):
    k, b, mu = d["kernel"], d["region"], d["initial"]
    rows = _route_witness(k, b, result["exit_rows"])
    raw = result["mean_rows"]
    _require(type(raw) is list and len(raw) == len(b))
    finite = {i: _number(m) for i, m in zip(b, raw) if sum(rows[i]) == 1}
    for i, m in finite.items():
        _require(all(not k[i][j] or j in finite for j in b))
        _require(m >= 1 and m == 1 + sum(k[i][s] * finite[s] for s in finite))
    exits = [sum(mu[i] * rows[i][j] for i in b) for j in range(len(k))]
    mean = sum(mu[i] * x for i, x in finite.items()) if sum(exits) == 1 else "infinity"
    return dict(exit_rows=list(rows.values()), mean_rows=[finite.get(i, "infinity") for i in b],
                mean_steps=mean), exits


def _restart(d, result):
    k, target = d["kernel"], d["target"]
    lifetime, exits = _lifetime(d, result)
    onward = _route_witness(k, target, result["target_exit_rows"])
    start = [x if j in target else Fraction(0) for j, x in enumerate(exits)]
    future = _backward(start, [k] * d["lag"])
    lost = sum(exits[i] * sum(onward[i]) for i in target)
    finite, _ = _finite(d)
    return dict(**finite, **lifetime, eventual_exit=exits, never_exit=1 - sum(exits),
                destination=_normalize(exits), target_exit_rows=list(onward.values()),
                target_mass=sum(future), retained_forever=sum(future) - lost, restarted=future,
                conditional_restart=_normalize(future))


def _paths(d, dwell):
    """Enumerate positive leaves up to the last arrival at or before time."""
    k, t, region = d["kernel"], d["time"], d["region"]
    ticks = [Fraction(0)] * (1 + t // min(dwell))
    duration, endpoint = [Fraction(0)] * len(k), [Fraction(0)] * len(k)
    joint = [[Fraction(0)] * len(k) for _ in k]
    events = {}
    live = Fraction(0)

    def visit(path, weight):
        nonlocal live
        start, i = path[-1]
        arrival = start + dwell[i]
        if arrival <= t:
            for j, p in enumerate(k[i]):
                if p:
                    visit(path + [(arrival, j)], weight * p)
            return
        ticks[len(path) - 1] += weight
        seen = next(state for time, state in reversed(path) if time <= d["observe"])
        joint[seen][i] += weight
        endpoint[i] += weight
        for time, state in path:
            duration[state] += weight * min(dwell[state], t - time)
        for time, state in path:
            if state not in region:
                if time not in events:
                    events[time] = [Fraction(0)] * len(k)
                events[time][state] += weight
                break
        else:
            live += weight

    for j, p in enumerate(d["initial"]):
        if p:
            visit([(Fraction(0), j)], p)
    _require(sum(duration) == t and sum(ticks) == sum(endpoint) == 1)
    return dict(tick_law=ticks, duration=duration, endpoint=endpoint, joint=joint, survival=live,
                first_exit=[dict(time=time, mass=events[time]) for time in sorted(events)],
                min_dwell=min(dwell), max_dwell=max(dwell))


def _holding(d, result):
    a, b = d["dwell"], d["other_dwell"]
    left, right = _paths(d, a), _paths(d, b)
    faster = all(x <= y for x, y in zip(a, b))
    slower = all(x >= y for x, y in zip(a, b))
    if faster:
        _require(left["survival"] <= right["survival"])
    if slower:
        _require(left["survival"] >= right["survival"])
    bounds = [Fraction(0)]
    while len(bounds) < max(len(left["tick_law"]), len(right["tick_law"])):
        bounds.append(max(bounds[-1] + abs(x - y) for x, y in zip(a, b)))
    return dict(first=left, second=right, first_no_slower=faster, second_no_slower=slower,
                arrival_gap_bounds=bounds)


def _discounted(d, result):
    k, mu, rate, discount = d["kernel"], d["initial"], d["rate"], d["discount"]
    lifetime, _ = _lifetime(d, result)
    mean = lifetime["mean_steps"]
    u = _vector(result["discounted_duration"], len(k))
    v = _vector(result["discounted_pre_exit"], len(k))
    # Positive discount makes both balance systems strictly contractive.
    for j in range(len(k)):
        _require(0 <= v[j] <= u[j])
        for law, keep in ((u, True), (v, j in d["region"])):
            inflow = sum(x * row[j] for x, row in zip(law, k)) if keep else 0
            _require(discount * law[j] == mu[j] + rate * (inflow - law[j]))
    exits = [Fraction(0)] * len(k)
    for i in d["region"]:
        for j in range(len(k)):
            if j not in d["region"]:
                exits[j] += v[i] * rate * k[i][j]
    _require(sum(exits) + discount * sum(v) == 1)
    terminal = [discount * x for x in u]
    _require(sum(terminal) == 1)
    score = sum(x * f for x, f in zip(terminal, d["reward"]))
    return dict(**lifetime, mean_time=mean if mean == "infinity" else mean / rate,
                discounted_duration=u, discounted_pre_exit=v, first_exit=exits, survival=discount * sum(v),
                endpoint=terminal, score_integral=score / discount, normalized_score=score)


def _regenerative(d, result):
    k, r, residual, reward = d["kernel"], d["r"], d["residual"], d["reward"]
    pi = _vector(result["stationary"], len(k))
    h = _vector(result["poisson"], len(k))
    _require(min(pi) >= 0 and sum(pi) == 1 and _backward(pi, [k]) == pi)
    mean = (1 - r) * sum(x * y for x, y in zip(d["seed"], h))
    _require(mean == sum(p * f for p, f in zip(pi, reward)))
    for i, row in enumerate(residual):
        _require(h[i] == reward[i] + r * sum(x * y for x, y in zip(row, h)))
        _require(h[i] - sum(x * y for x, y in zip(k[i], h)) == reward[i] - mean)
    budget = sum(p * abs(f) for p, f in zip(pi, reward)) / (1 - r)
    # Common resets cancel in the signed difference with the invariant law.
    delta = [p - q for p, q in zip(d["initial"], pi)]
    bound = r ** d["horizon"]
    diff = [bound * x for x in _backward(delta, [residual] * d["horizon"])]
    tv = sum((x for x in diff if x > 0), Fraction(0))
    _require(tv <= bound and sum(diff) == 0)
    return dict(stationary=pi, poisson=h, mean_reward=mean, renewal_abs_budget=budget, tv=tv,
                tv_bound=bound, endpoint=[x + y for x, y in zip(pi, diff)])


def _marked(d, result):
    word, mu, marks = d["word"], d["initial"], d["marks"]
    joint = _backward(mu, [marks[i] for i in word])
    plain = _backward(mu, [d["kernel"]] * len(word))
    p = d["discount"] / (d["discount"] + d["rate"])
    ticks = p * (1 - p) ** len(word)
    horizon = [ticks * x for x in joint]
    return dict(word_mass=sum(joint), joint=joint, conditional=_normalize(joint), erased=plain,
                exact_ticks=ticks, horizon_word_mass=sum(horizon), horizon_joint=horizon)


def _gates(k, region, basin, bits, target, report):
    reach, _, groups = _classes(k)
    active = [list(g) for g in groups if any(g[0] in reach[i] for i in basin)]
    _require(type(report) is dict)
    rows = report["stationary"]
    _require(type(rows) is list and len(rows) == len(active))
    stationary, masses = [], []
    for group, raw in zip(active, rows):
        pi = _vector(raw, len(group))
        _require(min(pi) > 0 and sum(pi) == 1)
        for j, p in zip(group, pi):
            _require(p == sum(w * k[i][j] for i, w in zip(group, pi)))
        stationary.append(pi)
        masses.append(sum(p * bits[i] for i, p in zip(group, pi)))
    invariant = all(reach[i] <= set(region) for i in region)
    varied = any(bits[i] != bits[region[0]] for i in region)
    return dict(invariant=invariant, varied=varied, classes=active, stationary=stationary,
                true_mass=masses, exact_gr=invariant and varied and set(masses) == {target})


def _switch(d, result):
    k, n, b, t = d["kernel"], d["intervened"], d["region"], d["target"]
    bits, starts = d["descriptor"], d["comparison"]
    source = _gates(k, b, d["basin"], bits, d["source_true_mass"], result["source"])
    goal = _gates(n, t, d["target_basin"], bits, d["target_true_mass"], result["target"])
    base = _route_witness(k, b, result["baseline_exit"])
    treatment = _route_witness(n, b, result["treated_exit"])
    destination = _route_witness(n, t, result["target_exit"])
    effects, routing, retention = [], [], []
    for i in starts:
        survival_a, survival_b = 1 - sum(base[i]), 1 - sum(treatment[i])
        effects.append(abs(survival_a - survival_b))
        routed = sum(treatment[i][j] for j in d["target_basin"])
        loss = sum(treatment[i][j] * sum(destination[j]) for j in d["target_basin"])
        routing.append(routed)
        retention.append(routed - loss)
    passes = source["exact_gr"] and goal["exact_gr"] and all(1 - x <= d["eta"] for x in routing)
    if passes:
        _require(min(effects) >= 1 - d["eta"] and retention == routing)
    return dict(source=source, target=goal, baseline_exit=list(base.values()),
                treated_exit=list(treatment.values()), target_exit=list(destination.values()),
                effects=effects, margin=min(effects), routed=routing, retained=retention,
                routed_occupation=retention if goal["exact_gr"] else None,
                switch_certificate=passes, guaranteed_margin=1 - d["eta"] if passes else None,
                uniform_relative_pr=source["exact_gr"] and all(effects))


def _pair(d, result):
    k, mu, region = d["kernel"], d["initial"], d["region"]
    n, states = d["order"], range(len(k))
    x, y = d["rate"] * d["observe"], d["rate"] * d["time"]

    def series(mean, event, stop=False):
        # Backward event probabilities for each possible start and tick count.
        weight = [mean ** i / factorial(i) for i in range(n + 1)]
        tail = mean ** (n + 1) * (n + 2) / ((n + 2 - mean) * factorial(n + 1))
        value = [Fraction(i in event) for i in states]
        partial = [Fraction(0)] * len(k)
        for coefficient in weight:
            partial = [a + p * coefficient for a, p in zip(partial, value)]
            value = [value[i] if stop and i not in region else sum(k[i][j] * value[j] for j in states)
                     for i in states]
        # Bound the complement from below to get the upper endpoint.
        return [[a / (sum(weight) + tail), 1 - (sum(weight) - a) / (sum(weight) + tail)]
                for a in partial]

    def mixture(rows):
        return [sum(mu[i] * rows[i][side] for i in states) for side in range(2)]

    before = [mixture(series(x, [i])) for i in states]
    after = [series(y - x, [j]) for j in states]
    joint = [[[before[i][s] * after[j][i][s] for s in range(2)] for j in states] for i in states]
    first = [[Fraction(0), Fraction(0)] if i in region else mixture(series(y, [i], True)) for i in states]
    survival = mixture(series(y, region, True))
    cut = d["threshold"]
    status = "open"
    if cut >= survival[1]:
        status = "at_or_below"
    elif cut < survival[0]:
        status = "above"
    return dict(joint=joint, first_exit=first, survival=survival, survival_test=status)


def verify(operation: str, subject: dict, result: dict) -> bool:
    if type(result) is not dict:
        return False
    try:
        d = parse(operation, subject)
        check = {"scoped_switch": _switch, "poisson_pair": _pair,
                 "class_entry": _entry, "quasi_stationary": _qsd, "exit_restart": _restart, "holding_clock": _holding,
                 "regenerative_chain": _regenerative, "discounted_clock": _discounted, "marked_clock": _marked}
        return _same(result, check[operation](d, result))
    except (ValueError, KeyError, AppError):
        return False
