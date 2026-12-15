"""Finite two-player diagnostics and exact arithmetic for the named games."""

from fractions import Fraction
from math import isqrt

from ..engines.rational_linear import solve_unique
from .games_common import parse_engagement, parse_pricing, parse_record, parse_resistance

OPERATIONS = {
    "mode_resistance": ("Check both players' one-shot incentives and stationary mode resistance.",
                        ["6.1", "6.3"]),
    "threshold_engagement": ("Separate threshold incentives, closure, Perron growth and withdrawal.",
                             ["6.4", "6.5", "6.6"]),
    "brown_mackay_grid": ("Solve the frozen pricing grid and compare a constant replacement trigger.",
                          ["28.6"]),
    "action_record": ("Compare world and shifted action-record laws under a dated policy change.",
                      ["6.9"]),
}

EXAMPLES = {
    "mode_resistance": {
        "discount": ["3/4", "3/4"], "stationary": ["1/2", "1/2", "0"],
        "states": [
            {"modes": [[0, 1], [0, 1]], "selected": [0, 0],
             "outcomes": [[["1", "1", ["1/2", "1/2", "0"]], ["1", "2", ["0", "0", "1"]]],
                          [["2", "1", ["0", "0", "1"]], ["2", "2", ["0", "0", "1"]]]]},
            {"modes": [[0, 1], [0, 1]], "selected": [0, 0],
             "outcomes": [[["1", "1", ["1/2", "1/2", "0"]], ["1", "2", ["0", "0", "1"]]],
                          [["2", "1", ["0", "0", "1"]], ["2", "2", ["0", "0", "1"]]]]},
            {"modes": [[0, 1], [0, 1]], "selected": [0, 0],
             "outcomes": [[["0", "0", ["0", "0", "1"]], ["0", "0", ["0", "0", "1"]]],
                          [["0", "0", ["0", "0", "1"]], ["0", "0", ["0", "0", "1"]]]]},
        ],
    },
    "threshold_engagement": {
        "benefit": ["2", "2"], "cost": ["1", "1"], "half_saturation": ["1", "1"],
        "discount": ["3/4", "1/2"], "decay": ["1/2", "1/2"],
        "coupling": ["1", "1/2"], "point": ["1", "2"],
    },
    "brown_mackay_grid": {
        "model": "BM-FG-TURN-0.005-v0.4", "threshold": "3/2", "replacement": [200, 200],
    },
    "action_record": {
        "states": [
            {"modes": [[0, 1], [0]], "selected": [0, 0],
             "outcomes": [[["1", "1", ["1/2", "1/2"]]], [["0", "1", ["1/2", "1/2"]]]]},
            {"modes": [[0, 1], [0]], "selected": [0, 0],
             "outcomes": [[["1", "1", ["1/2", "1/2"]]], [["0", "1", ["1/2", "1/2"]]]]},
        ],
        "start": ["1", "0"], "player": 0, "schedule": [[None, None], [1, 1]],
        "region": [0, 1], "event": [1, 1],
    },
}


def _dot(row, values):
    return sum(a * b for a, b in zip(row, values))


def _resistance(subject):
    states, discount, mu = parse_resistance(subject)
    chosen = [s.outcomes[s.selected[0]][s.selected[1]] for s in states]
    kernel = [cell[2] for cell in chosen]
    if tuple(_dot(mu, col) for col in zip(*kernel)) != mu:
        raise ValueError("the supplied law is not invariant under the selected profile")
    players = []
    for i, beta in enumerate(discount):
        matrix = [[int(x == y) - beta * p for y, p in enumerate(row)]
                  for x, row in enumerate(kernel)]
        values = solve_unique(matrix, [cell[i] for cell in chosen])
        rows, diagnostic = [], []
        for x, state in enumerate(states):
            actions = state.modes[i]
            selected = state.selected[i]
            q = []
            for a in range(len(actions)):
                joint = list(state.selected)
                joint[i] = a
                cell = state.outcomes[joint[0]][joint[1]]
                q.append(cell[i] + beta * _dot(cell[2], values))
            if max(q) > values[x]:
                raise ValueError(f"profitable one-shot deviation by player {i} at state {x}")
            other = [a for a, mode in enumerate(actions) if mode != actions[selected]]
            width = max(q) - min(q)
            margin = values[x] - max(q[a] for a in other) if other else None
            normalized = margin / width if other and width else Fraction(0)
            diagnostic.append(normalized)
            rows.append({"q": list(map(str, q)), "mode_changes": other,
                         "range": str(width), "margin": str(margin) if other else None,
                         "normalized": str(normalized) if other else None})
        drift = [_dot(row, diagnostic) - diagnostic[x] for x, row in enumerate(kernel)]
        players.append({"values": list(map(str, values)), "rows": rows,
                        "zero_extended_drift": list(map(str, drift)),
                        "stationary_level": str(_dot(mu, diagnostic)),
                        "stationary_drift": str(_dot(mu, drift))})
    return {"one_shot_optimal": True, "players": players}


def _engagement(subject):
    benefit, cost, half, decay, alpha, point = parse_engagement(subject)
    # sigma_i(z) = z/(half_i + z). Player i's cost sets the other coordinate's threshold.
    theta = [half[j] * cost[j] / (benefit[j] - cost[j]) for j in (1, 0)]
    keep = [1 - d for d in decay]
    slack = [alpha[i] * theta[1-i] - decay[i] * theta[i] for i in range(2)]
    closed = min(slack) >= 0
    inside = all(x >= t for x, t in zip(point, theta))
    withdraw = [p*x for p, x in zip(keep, point)]
    cross = [alpha[i] * point[1-i] if inside else Fraction(0) for i in range(2)]
    advantage = [benefit[i]*point[j]/(half[i]+point[j]) - cost[i] if inside else cost[i]
                 for i, j in ((0, 1), (1, 0))]

    center = sum(keep) / 2
    rad = ((decay[0]-decay[1])/2)**2 + alpha[0]*alpha[1]
    numerator, denominator = isqrt(rad.numerator), isqrt(rad.denominator)
    rational = numerator**2 == rad.numerator and denominator**2 == rad.denominator
    shift = center - keep[0]
    target = None
    if rational:
        root = Fraction(numerator, denominator)
        lower = upper = center + root
        first = alpha[0] / (alpha[0] + shift + root)
        target = [str(first), str(1-first)]
    else:
        scale = 10**9
        floor = isqrt(rad.numerator * scale**2 // rad.denominator)
        lower, upper = center + Fraction(floor, scale), center + Fraction(floor+1, scale)
    diff = alpha[0]*alpha[1] - decay[0]*decay[1]
    sign = (diff > 0) - (diff < 0)
    return {
        "threshold": list(map(str, theta)), "profile_equilibrium": True,
        "closure_slack": list(map(str, slack)), "closed": closed,
        "point": {"policy": "EE" if inside else "WW",
                  "stage_advantage": list(map(str, advantage)),
                  "next": [str(w+c) for w, c in zip(withdraw, cross)],
                  "withdrawal_next": list(map(str, withdraw)), "cross_effect": list(map(str, cross))},
        "engagement_matrix": {
            "center": str(center), "radicand": str(rad), "lambda_bounds": [str(lower), str(upper)],
            "growth_sign": sign, "ray_first": str(alpha[0]), "ray_second_offset": str(shift),
            "rational_composition": target,
        },
        "closed_region_growth_sign": sign if closed else None,
        "permanent_withdrawal_factor": str(max(keep)),
        "positive_growth_margin": (1 if sign > 0 else 0) if closed else None,
    }


def _pricing(subject):
    tau, replacement = parse_pricing(subject)
    grid = range(601)

    def profit(i, j):
        return i*(800-3*i+2*j)

    # Round the concave vertex to a nearest grid index, breaking half ties down.
    br = [(800+2*j+2)//6 for j in grid]
    fallback = [profit(j, br[j]) for j in grid]
    top, next_best = sorted(grid, key=lambda j: -fallback[j])[:2]
    best = second = -1
    high = 0
    cutoff = (200*tau.numerator + tau.denominator-1)//tau.denominator
    for q in grid:
        j = next_best if q == top else top
        off = fallback[j]
        for r in grid:
            target = profit(q, r)
            price = (r, q) if target >= off else (br[j], j)
            if (r, q) == replacement:
                treated = price
            if min(price) >= cutoff:
                high += 1
            score = profit(*price)
            if score > best:
                second, best = best, score
                optimum, settled = (r, q), price
                response_gap = target - off
            elif score > second:
                second = score
    if second == best or optimum != settled:
        raise ValueError("frozen grid lacks a unique compliant optimum")
    baseline_high = min(settled) >= cutoff
    treated_high = min(treated) >= cutoff
    beta = Fraction(19, 20)
    gap = Fraction(best-second, 160000)
    return {
        "triggers": len(grid)**2, "optimal_indices": list(optimum),
        "prices": [str(Fraction(i, 200)) for i in settled],
        "profits": [str(Fraction(s, 160000)) for s in (best, profit(*settled[::-1]))],
        "compliance_gap": str(Fraction(response_gap, 160000)),
        "runner_up_profit": str(Fraction(second, 160000)),
        "selection_gap": str(gap), "root_gap": str(beta**2 * gap),
        "replacement_settlement": [str(Fraction(i, 200)) for i in treated],
        "high_roots": (601-cutoff)**2, "high_responses": high,
        "baseline_survival": str(int(baseline_high)), "replacement_survival": str(int(treated_high)),
        "survival_distance": str(int(baseline_high != treated_high)),
        "survival_loss_interval": [str(Fraction(min(pair), 200)) for pair in (treated, settled)]
                                  if min(treated) < min(settled) else None,
    }


def _record(subject):
    states, start, player, schedule, region, (date, action) = parse_record(subject)

    def trace(treated):
        paths = [([x], [None], p) for x, p in enumerate(start) if p]
        for row in schedule:
            extended = []
            for xs, records, mass in paths:
                x = xs[-1]
                joint = list(states[x].selected)
                if treated and row[x] is not None:
                    joint[player] = row[x]
                law = states[x].outcomes[joint[0]][joint[1]][2]
                for y, p in enumerate(law):
                    if p:
                        extended.append((xs+[y], records+[joint], mass*p))
            paths = extended
        world, full, output = {}, {}, []
        survival = marked = Fraction(0)
        for xs, records, mass in paths:
            world[tuple(xs)] = mass
            full[tuple(xs), tuple(map(tuple, records[1:]))] = mass
            if region.issuperset(xs):
                survival += mass
            if records[date+1][player] == action:
                marked += mass
            output.append({"world": xs, "record": records, "mass": str(mass)})
        return {"paths": output, "survival": str(survival), "event": str(marked)}, world, full

    def distance(p, q):
        return str(sum(abs(p.get(k, 0)-q.get(k, 0)) for k in p.keys() | q.keys())/2)

    # Evaluate each region start even if the supplied initial law assigns
    # zero mass to it. Use backward recursion on the dated policy.
    def by_start(treated):
        survival = [Fraction(int(x in region)) for x in range(len(states))]
        marked = [Fraction(0)]*len(states)
        for t in reversed(range(len(schedule))):
            alive, event = [], []
            for x, state in enumerate(states):
                joint = list(state.selected)
                if treated and schedule[t][x] is not None:
                    joint[player] = schedule[t][x]
                p = state.outcomes[joint[0]][joint[1]][2]
                alive.append(_dot(p, survival) if x in region else Fraction(0))
                event.append(Fraction(int(joint[player] == action)) if t == date else _dot(p, marked))
            survival, marked = alive, event
        return survival, marked

    comparison = {"starts": sorted(region)}
    for key, a, b in zip(("survival", "event"), by_start(False), by_start(True)):
        comparison[key] = {"baseline": [str(a[x]) for x in sorted(region)],
                           "treated": [str(b[x]) for x in sorted(region)],
                           "margin": str(min(abs(a[x]-b[x]) for x in region))}
    baseline, left, recorded_left = trace(False)
    treated, right, recorded_right = trace(True)
    return {"baseline": baseline, "treated": treated, "comparison": comparison,
            "world_tv": distance(left, right), "recorded_tv": distance(recorded_left, recorded_right)}


def compute(operation: str, subject: dict) -> dict:
    routines = {"mode_resistance": _resistance, "threshold_engagement": _engagement,
                "brown_mackay_grid": _pricing, "action_record": _record}
    if operation not in routines:
        raise ValueError("unsupported game operation")
    return routines[operation](subject)
