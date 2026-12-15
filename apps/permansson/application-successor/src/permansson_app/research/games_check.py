"""Independent finite-game checks by residuals, quadratic identities and counting."""

from fractions import Fraction
from heapq import nlargest
from itertools import product
from math import isqrt, prod

from ..errors import AppError
from ..finite_world import exact_result
from ..identity import canonical_bytes
from .games_common import parse_engagement, parse_pricing, parse_record, parse_resistance


def _equal(left, right):
    return left == right and canonical_bytes(left) == canonical_bytes(right)


def _values(raw, length):
    if type(raw) is not list or len(raw) != length:
        raise ValueError("invalid result vector")
    return [exact_result(x) for x in raw]


def _incentives(subject, result):
    states, discount, mu = parse_resistance(subject)
    n = len(states)
    kernel = [s.outcomes[s.selected[0]][s.selected[1]][2] for s in states]
    incoming = [sum(mu[x]*kernel[x][y] for x in range(n)) for y in range(n)]
    if incoming != list(mu):
        return False

    players = []
    for i, beta in enumerate(discount):
        # Discounted Bellman equations have a unique solution, so there is no
        # need to perform a second elimination or trust the solver's pivots.
        v = _values(result["players"][i]["values"], n)
        rows, f = [], []
        for x, state in enumerate(states):
            left, right = state.selected
            cells = state.outcomes[left] if i else [row[right] for row in state.outcomes]
            loss = [v[x]-c[i]-sum(beta*c[2][y]*v[y] for y in range(n)) for c in cells]
            a = state.selected[i]
            if loss[a] or min(loss) < 0:
                return False
            labels = state.modes[i]
            changes = [k for k in range(len(cells)) if labels[k] != labels[a]]
            margin = min((loss[k] for k in changes), default=None)
            scale = max(loss)
            f.append(margin/scale if changes and scale else Fraction(0))
            rows.append({"q": [str(v[x]-d) for d in loss], "mode_changes": changes,
                         "range": str(scale), "margin": None if margin is None else str(margin),
                         "normalized": str(f[-1]) if changes else None})
        drift = [sum(p*(f[y]-f[x]) for y, p in enumerate(row)) for x, row in enumerate(kernel)]
        mean = sum(mu[x]*drift[x] for x in range(n))
        if mean != 0:
            return False
        players.append({"values": list(map(str, v)), "rows": rows,
                        "zero_extended_drift": list(map(str, drift)),
                        "stationary_level": str(sum(incoming[x]*f[x] for x in range(n))),
                        "stationary_drift": "0"})
    return _equal(result, {"one_shot_optimal": True, "players": players})


def _threshold(subject, result):
    b, c, half, decay, a, point = parse_engagement(subject)
    theta = _values(result["threshold"], 2)

    def surplus(i, source):
        z = source[1-i]
        return ((b[i]-c[i])*z-c[i]*half[i]) / (z+half[i])

    if min(theta) <= 0 or any(surplus(i, theta) for i in range(2)):
        return False
    u, v = 1-decay[0], 1-decay[1]

    def move(z):
        return [u*z[0]+a[0]*z[1], a[1]*z[0]+v*z[1]]

    slack = [y-x for x, y in zip(theta, move(theta))]
    closed = all(s >= 0 for s in slack)
    engage = all(surplus(i, point) >= 0 for i in range(2))
    stop = [u*point[0], v*point[1]]
    forward = move(point) if engage else stop
    advantage = [surplus(i, point) for i in range(2)] if engage else c

    # Derive the discriminant from the trace and determinant. Verify an
    # irrational root by bracketing the increasing branch of the quadratic.
    mid = (u+v)/2
    determinant = u*v - a[0]*a[1]
    rad = mid**2 - determinant
    lo, hi = _values(result["engagement_matrix"]["lambda_bounds"], 2)
    if lo < mid:
        return False
    rational = isqrt(rad.numerator*rad.denominator)**2 == rad.numerator*rad.denominator
    composition = None
    if rational:
        if lo != hi or (lo-u)*(lo-v) != a[0]*a[1]:
            return False
        # An alternative eigenvector is (lambda-v, a_2).
        total = lo-v+a[1]
        composition = [str((lo-v)/total), str(a[1]/total)]
    else:
        if (hi-lo)*10**9 != 1 or ((lo-mid)*10**9).denominator != 1:
            return False
        if not (lo-u)*(lo-v) < a[0]*a[1] < (hi-u)*(hi-v):
            return False
    at_one = 1-(u+v)+determinant
    sign = (at_one < 0)-(at_one > 0)
    if closed and sign != int(any(slack)):
        return False
    expected = {
        "threshold": list(map(str, theta)), "profile_equilibrium": True,
        "closure_slack": list(map(str, slack)), "closed": closed,
        "point": {"policy": "EE" if engage else "WW",
                  "stage_advantage": list(map(str, advantage)),
                  "next": list(map(str, forward)), "withdrawal_next": list(map(str, stop)),
                  "cross_effect": [str(x-y) for x, y in zip(forward, stop)]},
        "engagement_matrix": {
            "center": str(mid), "radicand": str(rad), "lambda_bounds": [str(lo), str(hi)],
            "growth_sign": sign, "ray_first": str(a[0]), "ray_second_offset": str(v-mid),
            "rational_composition": composition,
        },
        "closed_region_growth_sign": sign if closed else None,
        "permanent_withdrawal_factor": str(1-min(decay)),
        "positive_growth_margin": int(any(slack)) if closed else None,
    }
    return _equal(result, expected)


def _grid(subject, result):
    tau, (replacement_r, replacement_q) = parse_pricing(subject)
    grid = range(601)
    floor_price = next(x for x in grid if x >= 200*tau)

    def revenue(own, other):
        return 800*own + 2*own*other - 3*own**2

    # Direct static optimization. Iteration order breaks ties in favour of
    # smaller indices. Maximize the response again with each target excluded.
    br = [max(grid, key=lambda i: revenue(i, j)) for j in grid]
    b = [revenue(j, br[j]) for j in grid]
    high = 0
    finalists = []
    for q in grid:
        j = max((x for x in grid if x != q), key=b.__getitem__)
        # B's target return is affine in r. Its weak upper level set is
        # [first, 600], or empty when first = 601.
        deficit = b[j]-revenue(q, 0)
        first = 601 if not q else min(601, max(0, -((-deficit)//(2*q))))
        if q >= floor_price:
            high += 601-max(first, floor_price)
        if min(j, br[j]) >= floor_price:
            high += first
        if q == replacement_q:
            treated = (replacement_r, q) if replacement_r >= first else (br[j], j)
        # Noncompliant triggers have identical returns. On the compliant
        # interval strict concavity puts both top values at or next to its peak.
        for r in range(min(first, 2)):
            finalists.append((revenue(br[j], j), r, q, False, 0))
        if first <= 600:
            peak = max(br[q], first)
            for r in range(max(first, peak-1), min(600, peak+1)+1):
                finalists.append((revenue(r, q), r, q, True, revenue(q, r)-b[j]))
    top, runner = nlargest(2, finalists)
    best, r, q, compliant, gap = top
    if not compliant or best <= runner[0]:
        return False

    def money(amount):
        return str(Fraction(amount, 160000))

    def price(index):
        return str(Fraction(index, 200))

    base, changed = min(r, q), min(treated)
    expected = {
        "triggers": 601*601, "optimal_indices": [r, q],
        "prices": [price(r), price(q)], "profits": [money(best), money(revenue(q, r))],
        "compliance_gap": money(gap), "runner_up_profit": money(runner[0]),
        "selection_gap": money(best-runner[0]),
        "root_gap": str(Fraction(361*(best-runner[0]), 64000000)),
        "replacement_settlement": [price(x) for x in treated],
        "high_roots": sum(i >= floor_price for i in grid)**2, "high_responses": high,
        "baseline_survival": "1" if base >= floor_price else "0",
        "replacement_survival": "1" if changed >= floor_price else "0",
        "survival_distance": str(int(min(base, changed) < floor_price <= max(base, changed))),
        "survival_loss_interval": [price(changed), price(base)] if changed < base else None,
    }
    return _equal(result, expected)


def _records(subject, result):
    states, start, player, rules, region, (date, action) = parse_record(subject)
    paths = [[], []]
    survives, marked = [Fraction(0)]*2, [Fraction(0)]*2
    scores = {key: [[Fraction(0)]*len(states) for _ in range(2)] for key in ("survival", "event")}
    world_overlap = full_overlap = Fraction(0)
    for xs in product(range(len(states)), repeat=len(rules)+1):
        chosen = [list(states[x].selected) for x in xs[:-1]]
        altered = [pair.copy() for pair in chosen]
        for t, rule in enumerate(rules):
            if rule[xs[t]] is not None:
                altered[t][player] = rule[xs[t]]
        masses = []
        for k, moves in enumerate((chosen, altered)):
            conditional = prod(states[xs[t]].outcomes[a][b][2][xs[t+1]]
                               for t, (a, b) in enumerate(moves))
            if all(x in region for x in xs):
                scores["survival"][k][xs[0]] += conditional
            if moves[date][player] == action:
                scores["event"][k][xs[0]] += conditional
            p = start[xs[0]]*conditional
            masses.append(p)
            if p:
                paths[k].append({"world": list(xs), "record": [None, *moves], "mass": str(p)})
                if all(x in region for x in xs):
                    survives[k] += p
                if moves[date][player] == action:
                    marked[k] += p
        world_overlap += min(masses)
        if chosen == altered:
            full_overlap += min(masses)
    expected = {key: {"paths": paths[k], "survival": str(survives[k]), "event": str(marked[k])}
                for k, key in enumerate(("baseline", "treated"))}
    comparison = {"starts": sorted(region)}
    for key, (base, treated) in scores.items():
        rows = [(base[x], treated[x]) for x in sorted(region)]
        comparison[key] = {"baseline": [str(a) for a, _ in rows],
                           "treated": [str(b) for _, b in rows],
                           "margin": str(min(abs(a-b) for a, b in rows))}
    expected.update(world_tv=str(1-world_overlap), recorded_tv=str(1-full_overlap),
                    comparison=comparison)
    return _equal(result, expected)


def verify(operation: str, subject: dict, result: dict) -> bool:
    routines = {"mode_resistance": _incentives, "threshold_engagement": _threshold,
                "brown_mackay_grid": _grid, "action_record": _records}
    try:
        return type(result) is dict and operation in routines and routines[operation](subject, result)
    except (AppError, ValueError, TypeError, KeyError, IndexError, ArithmeticError):
        return False
