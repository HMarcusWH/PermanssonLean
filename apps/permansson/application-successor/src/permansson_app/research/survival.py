"""Finite exact QSD, first-exit, calendar-time and renewal calculations."""
from collections import defaultdict
from fractions import Fraction

from ..engines.ct_interval import _coefficients
from ..engines.exit import _eventual_exit
from ..engines.finite_survival import _survival_table
from ..engines.occupation import _stationary, bottom_classes
from ..engines.rational_linear import solve_unique
from .survival_common import parse


OPERATIONS = {
    "scoped_switch": ("Check switch retention and survival effects for actions choosing the next world state.",
                      ["10.4", "10.5", "10.6"]),
    "poisson_pair": ("Enclose two observation times, first exits and survival on one Poisson clock.", ["34.1"]),
    "class_entry": ("Bound the time to enter any recurrent class uniformly over starts.", ["7.1"]),
    "quasi_stationary": ("Test a killed-kernel eigenlaw, persistence and geometric exit routing.", ["4.6", "4.7", "10.2"]),
    "exit_restart": ("Resolve first exits, finite-lag restart and permanent destination retention.", ["10.1", "10.3"]),
    "holding_clock": ("Compare deterministic dwell schedules on one embedded chain.", ["34.3"]),
    "discounted_clock": ("Compute discounted occupation, survival and exit lifetime under Poisson ticks.", ["34.1"]),
    "regenerative_chain": ("Check a reset mixture, renewal reward budget and mixing bound.", ["9.3"]),
    "marked_clock": ("Compute a tick record and its endpoint at an exponential horizon.", ["34.1"]),
}

EXAMPLES = {
    "scoped_switch": {
        "kernel": [["0", "1", "0", "0", "0"], ["0", "0", "0", "0", "1"],
                   ["0", "0", "0", "1", "0"], ["0", "0", "0", "1", "0"], ["0", "0", "0", "0", "1"]],
        "intervened": [["1/2", "0", "1/2", "0", "0"], ["0", "1/2", "0", "1/2", "0"],
                       ["0", "0", "0", "1", "0"], ["0", "0", "0", "1", "0"], ["0", "0", "0", "0", "1"]],
        "region": [0, 1, 4], "basin": [0, 1], "comparison": [0, 1], "target": [2, 3], "target_basin": [2, 3],
        "descriptor": [False, False, False, True, True], "source_true_mass": "1", "target_true_mass": "1",
        "eta": "0",
    },
    "poisson_pair": {
        "kernel": [["0", "1"], ["1", "0"]], "initial": ["1", "0"], "region": [0],
        "rate": "1", "time": "1", "observe": "1/2", "order": 6, "threshold": "1/3",
    },
    "class_entry": {
        "kernel": [["1/2", "1/2", "0"], ["0", "0", "1"], ["0", "0", "1"]],
        "initial": ["1", "0", "0"], "horizon": 5,
    },
    "quasi_stationary": {
        "kernel": [["1/3", "1/3", "1/3", "0"], ["1/3", "1/3", "0", "1/3"],
                   ["0", "0", "1", "0"], ["0", "0", "0", "1"]],
        "region": [0, 1], "initial": ["1/2", "1/2", "0", "0"],
        "theta": "2/3", "horizon": 3, "eta": "19/27",
    },
    "exit_restart": {
        "kernel": [["1/4", "1/4", "1/4", "1/4"], ["0", "1", "0", "0"],
                   ["0", "0", "1", "0"], ["1", "0", "0", "0"]],
        "region": [0, 1], "initial": ["1", "0", "0", "0"],
        "target": [2, 3], "horizon": 2, "lag": 1,
    },
    "holding_clock": {
        "kernel": [["0", "1"], ["1", "0"]], "initial": ["1", "0"], "region": [0],
        "dwell": ["1", "2"], "other_dwell": ["2", "3"], "time": "3/2", "observe": "1/2",
    },
    "discounted_clock": {
        "kernel": [["0", "1"], ["1", "0"]], "initial": ["1", "0"], "region": [0],
        "rate": "2", "discount": "1", "reward": ["-1", "2"],
    },
    "regenerative_chain": {
        "kernel": [["1/3", "2/3"], ["1", "0"]], "initial": ["0", "1"],
        "residual": [["0", "1"], ["1", "0"]], "seed": ["1", "0"],
        "r": "2/3", "horizon": 4, "reward": ["-1", "2"],
    },
    "marked_clock": {
        "kernel": [["1"]], "initial": ["1"], "marks": [[["1/3"]], [["2/3"]]],
        "word": [1, 0], "rate": "2", "discount": "1",
    },
}


def _step(law, kernel):
    return [sum(x * p for x, p in zip(law, column)) for column in zip(*kernel)]


def _conditional(law):
    mass = sum(law)
    return [x / mass for x in law] if mass else None


def _finite(kernel, initial, region, horizon):
    live = initial
    survival, conditional, events = [Fraction(1)], [initial], []
    total = [Fraction(0)] * len(kernel)
    for _ in range(horizon):
        row = _step(live, kernel)
        escaped = [p if j not in region else Fraction(0) for j, p in enumerate(row)]
        live = [p - e for p, e in zip(row, escaped)]
        survival.append(sum(live))
        conditional.append(_conditional(live))
        events.append(escaped)
        total = [x + p for x, p in zip(total, escaped)]
    return dict(survival=survival, conditional=conditional, step_exit=events, finite_exit=total)


def _entry(kernel, initial, horizon):
    classes = bottom_classes(kernel)
    recurrent = {i for group in classes for i in group}
    transient = [i for i in range(len(kernel)) if i not in recurrent]
    rows = _survival_table(kernel, range(len(kernel)), transient, max(len(kernel), horizon))
    block = next(i for i, row in enumerate(rows) if i > 0 and max(row) < 1)
    return dict(classes=classes, block=block, entry=[1 - x for x in rows[block]],
                epsilon=1 - max(rows[block]), tail_bound=max(rows[block]) ** (horizon // block),
                outside_mass=sum(x * y for x, y in zip(initial, rows[horizon])))


def _qsd(kernel, initial, region, theta, horizon, eta):
    states = range(len(kernel))
    finite = _finite(kernel, initial, region, horizon)
    start = _survival_table(kernel, states, region, horizon)[-1]
    worst = min(start[i] for i in region)
    first = _step(initial, kernel)
    a = [Fraction(0) if j in region else first[j] for j in states]
    residual = [first[j] - a[j] - theta * initial[j] for j in states]
    valid = theta > 0 and not any(residual)
    geometric = None
    if valid:
        geometric = dict(mean_steps=1 / (1 - theta) if theta < 1 else "infinity",
                         eventual_exit=[x / (1 - theta) for x in a] if theta < 1 else a,
                         destination=_conditional(a))
    return dict(**finite, eigen_residual=residual, qsd=valid, geometric=geometric,
                start_survival=[start[i] for i in region], persistent=worst >= 1 - eta,
                qsd_quasi_regime=valid and worst >= 1 - eta)


def _routing(kernel, region):
    outside, law = _eventual_exit(kernel, region)
    return [[law[i][outside.index(j)] if j in outside else Fraction(0)
             for j in range(len(kernel))] for i in region]


def _lifetime(kernel, initial, region, routing):
    # On a finite chain almost-sure exit implies finite mean. The corresponding
    # states cannot transition inside the region to a state with positive escape defect.
    certain = [i for i, row in zip(region, routing) if sum(row) == 1]
    matrix = [[int(i == j) - kernel[i][j] for j in certain] for i in certain]
    means = dict(zip(certain, solve_unique(matrix, [1] * len(certain))))
    total = ("infinity" if any(initial[i] and i not in means for i in region)
             else sum(initial[i] * means[i] for i in certain))
    return dict(exit_rows=routing, mean_rows=[means.get(i, "infinity") for i in region],
                mean_steps=total)


def _restart(kernel, initial, region, target, horizon, lag):
    routes = _routing(kernel, region)
    exits = _step([initial[i] for i in region], routes)
    onward = _routing(kernel, target)
    arrival = [x if j in target else Fraction(0) for j, x in enumerate(exits)]
    retained = sum(arrival[i] * (1 - sum(row)) for i, row in zip(target, onward))
    future = arrival
    for _ in range(lag):
        future = _step(future, kernel)
    return dict(**_finite(kernel, initial, region, horizon),
                **_lifetime(kernel, initial, region, routes),
                eventual_exit=exits, never_exit=1 - sum(exits), destination=_conditional(exits),
                target_exit_rows=onward, target_mass=sum(arrival), retained_forever=retained,
                restarted=future, conditional_restart=_conditional(future))


def _calendar(kernel, initial, region, time, observe, dwell):
    states = range(len(kernel))
    limit = time // min(dwell)
    joint = [[Fraction(0)] * len(kernel) for _ in states]
    current = {(Fraction(0), i, True, None): x for i, x in enumerate(initial) if x}
    duration, endpoint = [Fraction(0)] * len(kernel), [Fraction(0)] * len(kernel)
    arrivals = defaultdict(lambda: [Fraction(0)] * len(kernel))
    counts = [Fraction(0)] * (limit + 1)
    for count in range(limit + 1):
        following = defaultdict(Fraction)
        for (start, i, alive, seen), mass in current.items():
            stop = start + dwell[i]
            if start <= observe < stop:
                seen = i
            duration[i] += mass * (min(stop, time) - start)
            if stop > time:
                joint[seen][i] += mass
                endpoint[i] += mass
                counts[count] += mass
                continue
            for j in states:
                if kernel[i][j]:
                    moved = mass * kernel[i][j]
                    if alive and j not in region:
                        arrivals[stop][j] += moved
                    following[stop, j, alive and j in region, seen] += moved
        current = following
    return dict(min_dwell=min(dwell), max_dwell=max(dwell), tick_law=counts,
                duration=duration, endpoint=endpoint, joint=joint,
                first_exit=[dict(time=t, mass=arrivals[t]) for t in sorted(arrivals)],
                survival=1 - sum((sum(row) for row in arrivals.values()), Fraction(0)))


def _holding(kernel, initial, region, time, observe, dwell, other_dwell):
    left = _calendar(kernel, initial, region, time, observe, dwell)
    right = _calendar(kernel, initial, region, time, observe, other_dwell)
    delta = [a - b for a, b in zip(dwell, other_dwell)]
    epsilon = max(map(abs, delta))
    steps = time // min(dwell + other_dwell)
    return dict(first=left, second=right, first_no_slower=max(delta) <= 0,
                second_no_slower=min(delta) >= 0, arrival_gap_bounds=[epsilon * i for i in range(steps + 1)])


def _resolvent(kernel, r):
    return [[int(i == j) - r * p for j, p in enumerate(row)] for i, row in enumerate(kernel)]


def _discounted(kernel, initial, region, rate, discount, reward):
    r = rate / (rate + discount)

    def integral(matrix):
        return solve_unique(list(zip(*_resolvent(matrix, r))), [x / (rate + discount) for x in initial])

    u = integral(kernel)
    stopped = integral([[x if j in region else Fraction(0) for j, x in enumerate(row)] for row in kernel])
    exits = [Fraction(0) if j in region else rate * x for j, x in enumerate(_step(stopped, kernel))]
    lifetime = _lifetime(kernel, initial, region, _routing(kernel, region))
    mean = lifetime["mean_steps"]
    value = sum(x * f for x, f in zip(u, reward))
    return dict(**lifetime, mean_time="infinity" if mean == "infinity" else mean / rate,
                discounted_duration=u, discounted_pre_exit=stopped, first_exit=exits, survival=discount * sum(stopped),
                endpoint=[discount * x for x in u], score_integral=value, normalized_score=discount * value)


def _regenerative(kernel, initial, residual, seed, r, horizon, reward):
    matrix = _resolvent(residual, r)
    pi = solve_unique(list(zip(*matrix)), [(1 - r) * x for x in seed])
    potential = solve_unique(matrix, reward)
    law = initial
    for _ in range(horizon):
        law = _step(law, kernel)
    return dict(stationary=pi, poisson=potential, mean_reward=sum(p * f for p, f in zip(pi, reward)),
                renewal_abs_budget=sum(p * abs(f) for p, f in zip(pi, reward)) / (1 - r),
                endpoint=law, tv=sum(abs(x - y) for x, y in zip(law, pi)) / 2, tv_bound=r ** horizon)


def _marked(kernel, initial, marks, word, rate, discount):
    joint = plain = initial
    for mark in word:
        joint, plain = _step(joint, marks[mark]), _step(plain, kernel)
    r = rate / (rate + discount)
    exact_ticks = (1 - r) * r ** len(word)
    return dict(word_mass=sum(joint), joint=joint, conditional=_conditional(joint), erased=plain,
                exact_ticks=exact_ticks, horizon_word_mass=exact_ticks * sum(joint),
                horizon_joint=[exact_ticks * x for x in joint])


def _gates(k, region, basin, bits, target):
    reachable = set(basin)
    for _ in k:
        reachable |= {j for i in reachable for j, p in enumerate(k[i]) if p}
    groups = [g for g in bottom_classes(k) if g[0] in reachable]
    stationary = [_stationary(k, group) for group in groups]
    masses = [sum((p for p, i in zip(pi, group) if bits[i]), Fraction(0))
              for pi, group in zip(stationary, groups)]
    varied = len({bits[i] for i in region}) == 2
    invariant = all(sum(k[i][j] for j in region) == 1 for i in region)
    return dict(invariant=invariant, varied=varied, classes=groups, stationary=stationary, true_mass=masses,
                exact_gr=invariant and varied and all(x == target for x in masses))


def _switch(kernel, intervened, region, basin, comparison, target, target_basin,
            descriptor, source_true_mass, target_true_mass, eta):
    source = _gates(kernel, region, basin, descriptor, source_true_mass)
    goal = _gates(intervened, target, target_basin, descriptor, target_true_mass)
    prior = _routing(kernel, region)
    after = _routing(intervened, region)
    leave = _routing(intervened, target)
    retain = {i: 1 - sum(row) for i, row in zip(target, leave)}
    chosen = [region.index(i) for i in comparison]
    effects = [abs(sum(prior[i]) - sum(after[i])) for i in chosen]
    routed = [sum(after[i][j] for j in target_basin) for i in chosen]
    permanent = [sum(after[i][j] * retain[j] for j in target_basin) for i in chosen]
    certified = source["exact_gr"] and goal["exact_gr"] and min(routed) >= 1 - eta
    return dict(source=source, target=goal, baseline_exit=prior, treated_exit=after, target_exit=leave,
                effects=effects, margin=min(effects), routed=routed, retained=permanent,
                routed_occupation=routed if goal["exact_gr"] else None,
                switch_certificate=certified, guaranteed_margin=1 - eta if certified else None,
                uniform_relative_pr=source["exact_gr"] and min(effects) > 0)


def _poisson(k, law, x, order):
    # Every omitted state mass lies between zero and the omitted scalar mass.
    terms, tail, lower, _ = _coefficients(x, order)
    partial = [Fraction(0)] * len(k)
    for term in terms:
        partial = [a + term * p for a, p in zip(partial, law)]
        law = _step(law, k)
    return [[a * lower, (a + tail) * lower] for a in partial]


def _pair(kernel, initial, region, rate, time, observe, order, threshold):
    states = range(len(kernel))
    earlier = _poisson(kernel, initial, rate * observe, order)
    joint = []
    for i, bounds in enumerate(earlier):
        delta = [Fraction(i == j) for j in states]
        later = _poisson(kernel, delta, rate * (time - observe), order)
        joint.append([[x * y for x, y in zip(bounds, event)] for event in later])
    # Make the first outside state absorbing so later returns cannot mask a departure.
    stopped = [kernel[i] if i in region else [Fraction(i == j) for j in states] for i in states]
    law = _poisson(stopped, initial, rate * time, order)
    first = [row if i not in region else [Fraction(0)] * 2 for i, row in enumerate(law)]
    survival = [sum(law[i][0] for i in region), 1 - sum(row[0] for row in first)]
    status = "above" if survival[0] > threshold else "at_or_below" if survival[1] <= threshold else "open"
    return dict(joint=joint, first_exit=first, survival=survival, survival_test=status)


def _encode(value):
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, (tuple, list)):
        return [_encode(x) for x in value]
    if isinstance(value, dict):
        return {key: _encode(x) for key, x in value.items()}
    return value


def compute(operation: str, subject: dict) -> dict:
    parameters = parse(operation, subject)
    run = {"scoped_switch": _switch, "poisson_pair": _pair,
           "class_entry": _entry, "quasi_stationary": _qsd, "exit_restart": _restart, "holding_clock": _holding,
           "regenerative_chain": _regenerative, "discounted_clock": _discounted, "marked_clock": _marked}
    return _encode(run[operation](**parameters))
