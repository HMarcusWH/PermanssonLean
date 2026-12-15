"""Independent finite transport receipt checker. No calls to the producer."""
from fractions import Fraction as F
from itertools import product

from ..errors import AppError
from ..finite_world import exact_result
from .transport_common import (array, fields, parse_discounted, parse_history, parse_lipschitz, parse_metric,
                               parse_occupation, parse_partition, parse_prefix, require)

ONE = F(1)
ZERO = F(0)


def _same(got, expected):
    if isinstance(expected, F):
        expected = str(expected)
    require(type(got) is type(expected), "wrong result type")
    if type(got) is dict:
        require(got.keys() == expected.keys(), "wrong result fields")
        for key in expected:
            _same(got[key], expected[key])
    elif type(got) is list:
        require(len(got) == len(expected), "wrong result dimension")
        for actual, ref in zip(got, expected):
            _same(actual, ref)
    else:
        require(got == expected, "incorrect result value")


def _probabilities(v, n):
    return [exact_result(x, probability=True) for x in array(v, n)]


def _positive_gap(p, q):
    return sum((x-y for x, y in zip(p, q) if x > y), ZERO)


def _expect(law, reward):
    return sum((p*reward[i] for i, p in enumerate(law)), ZERO)


def _lipschitz(result, d, centers, f, assignment, mu):
    raw = [exact_result(x) for x in array(result["raw"], len(d))]
    values = [exact_result(x) for x in array(result["extension"], len(d))]
    radius = sum(abs(v) for v in f)
    errors, costs = [], []
    for i, v in enumerate(values):
        gaps = [d[i][j]+u-raw[i] for j, u in zip(centers, f)]
        require(all(g >= 0 for g in gaps) and ZERO in gaps, "missing or invalid envelope minimizer")
        require(v == (raw[i] if abs(raw[i]) <= radius else radius if raw[i] > 0 else -radius),
                "incorrect clipping")
        require(all(abs(v-w) <= d[i][j] for j, w in enumerate(values)), "extension is not Lipschitz")
        errors.append(abs(v-f[assignment[i]]))
        costs.append(d[i][centers[assignment[i]]])
        require(errors[-1] <= costs[-1], "assignment error exceeds distance")
    require([values[j] for j in centers] == f, "changed center value")
    return dict(radius=radius, raw=raw, extension=values, errors=errors, costs=costs,
                mean_error=_expect(mu, errors), mean_bound=_expect(mu, costs))


def _w1(p, q, d):
    # A three point metric is a tripod. Each edge carries the absolute mass imbalance.
    if len(p) == 1:
        return ZERO
    if len(p) == 2:
        return abs(p[0]-q[0])*d[0][1]
    return sum(abs(p[i]-q[i])*(d[i][j]+d[i][k]-d[j][k])/2
               for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)])


def _sequential(result, distances, weights, left, right, supplied):
    da, dx, ds = distances
    na, nx, ns = map(len, distances)
    errors = [max(_w1(p, q, d) for p, q in zip(l, r))
              for l, r, d in zip(left, right, distances)]
    ea, ep, eu = errors

    def slope(count, rows, out, dist):
        return max((_w1(rows(i), rows(j), out)/dist[i][j]
                    for i in range(count) for j in range(i)), default=ZERO)

    cp = slope(na, right[1].__getitem__, dx, da)
    ca = max(slope(na, lambda i: right[2][i*nx+x], ds, da) for x in range(nx))
    cx = max(slope(nx, lambda x: right[2][i*nx+x], ds, dx) for i in range(na))

    tables = fields(result["plans"], "action world update")
    plans = []
    for stage, (l, r, d, raw) in enumerate(zip(left, right, distances, tables)):
        family = []
        for ij, raw_plan in enumerate(array(raw, len(l)*len(r))):
            i, j = divmod(ij, len(r))
            plan = [_probabilities(row, len(d)) for row in array(raw_plan, len(d))]
            require(all(sum(row) == l[i][k] and sum(col) == r[j][k]
                        for k, (row, col) in enumerate(zip(plan, zip(*plan)))), "wrong plan marginal")
            if supplied is None:
                require(all(plan[k][k] == min(l[i][k], r[j][k]) for k in range(len(d))),
                        "automatic plan did not maximize its diagonal")
            else:
                require(plan == supplied[stage][ij], "plan differs from supplied witness")
            price = sum(_expect(row, d[k]) for k, row in enumerate(plan))
            cap = (ea if stage == 0 else ep+cp*da[i][j] if stage == 1 else
                   eu+ca*da[i//nx][j//nx]+cx*dx[i%nx][j%nx])
            require(price <= cap, "conditional transport cost exceeds budget")
            family.append(plan)
        plans.append(family)
    alpha, world, update = plans

    def actual(model):
        a, p, u = model
        return [sum(a[0][i]*p[i][x]*u[i*nx+x][s] for i in range(na))
                for s in range(ns) for x in range(nx)]

    # Reconstruct each joint output atom by integrating back over the actions.
    states = list(product(range(ns), range(nx)))
    actions = list(product(range(na), repeat=2))
    joint = [[sum(alpha[0][i][j]*world[i*na+j][x][y]*update[(i*nx+x)*na*nx+j*nx+y][s][t]
                  for i, j in actions) for t, y in states] for s, x in states]
    p, q = actual(left), actual(right)
    require(list(map(sum, joint)) == p and list(map(sum, zip(*joint))) == q, "invalid induced marginals")
    action = sum(alpha[0][i][j]*da[i][j] for i, j in actions)
    world_cost = sum(joint[i][j]*dx[i%nx][j%nx] for i, j in product(range(len(states)), repeat=2))
    update_cost = sum(joint[i][j]*ds[i//nx][j//nx] for i, j in product(range(len(states)), repeat=2))
    a, b = weights
    p_budget = ep+cp*ea
    bound = a*(eu+ca*ea+cx*p_budget)+b*p_budget
    cost = a*update_cost+b*world_cost
    require(cost <= bound, "weighted bound violated")
    return dict(errors=errors, sensitivity=[cp, ca, cx], costs=[action, world_cost, update_cost],
                plans=dict(action=alpha, world=world, update=update), coupling=joint,
                left=p, right=q, weighted_cost=cost, weighted_bound=bound, max_metric_bound=bound/min(a, b))


def _push(p, mapping, n):
    return [sum((p[i] for i, label in enumerate(mapping) if label == j), ZERO) for j in range(n)]


def _common(p, target, mapping):
    aggregate = _push(p, mapping, len(target))
    retained = list(p)
    for i, label in enumerate(mapping):
        excess = aggregate[label]-target[label]
        if excess > 0:
            retained[i] -= p[i]*excess/aggregate[label]
    return retained, _positive_gap(aggregate, target)


def _advance(p, kernel):
    return [sum(p[i]*kernel[i][j] for i in range(len(p))) for j in range(len(kernel[0]))]


def _history(result, maps, initial, target, base, treated, score, threshold):
    def trace(steps):
        p, q = initial, target
        shared, eps = _common(p, q, maps[0])
        local, visits, product_mass = eps, eps, ONE-eps
        rows = []
        for t, (k, l, mask) in enumerate(steps):
            lifted, defects = zip(*[_common(k[i], l[j], maps[t+1]) for i, j in enumerate(maps[t])])
            kept = sum((x for x, good in zip(p, mask) if good), ZERO)
            cap = max((x for x, good in zip(defects, mask) if good), default=ZERO)
            mean = _expect(p, defects)
            local += mean
            visits += ONE-kept*(ONE-cap)
            product_mass *= min(map(sum, lifted))
            p, q = _advance(p, k), _advance(q, l)
            shared = _advance(shared, lifted)
            projected = _push(shared, maps[t+1], len(q))
            tv = _positive_gap(_push(p, maps[t+1], len(q)), q)
            require(all(x <= y for x, y in zip(shared, p)) and all(x <= y for x, y in zip(projected, q))
                    and tv <= local <= visits and tv <= ONE-sum(shared) <= ONE-product_mass,
                    "invalid history domination")
            rows.append(dict(defects=list(defects), good_max=cap, bad_mass=ONE-kept,
                             mean_defect=mean, fine=p, coarse=q, shared=shared, tv=tv,
                             local_bound=min(local, ONE), visit_bound=min(visits, ONE),
                             product_bound=ONE-product_mass))
        return dict(initial_tv=eps, steps=rows, fine_score=_expect(p, [score[i] for i in maps[-1]]),
                    coarse_score=_expect(q, score), budget=min(local, ONE-sum(shared)))

    a, b = trace(base), trace(treated)
    fine = abs(b["fine_score"]-a["fine_score"])
    coarse = abs(b["coarse_score"]-a["coarse_score"])
    lower = max(ZERO, fine-a["budget"]-b["budget"])
    require(lower <= coarse, "unsupported effect lower bound")
    return dict(baseline=a, treated=b, fine_effect=fine, coarse_effect=coarse,
                lower=lower, above_threshold=threshold < lower)


def _word_law(k, labels, start, horizon):
    # Keep one vector of hidden terminal masses per observable word.
    n = len(k)
    paths = {(labels[start],): [F(i == start) for i in range(n)]}
    for _ in range(horizon):
        nxt = {}
        for word, v in paths.items():
            for j, p in enumerate(_advance(v, k)):
                if p:
                    nxt.setdefault(word+(labels[j],), [ZERO]*n)[j] += p
        paths = nxt
    return {word: sum(v) for word, v in paths.items()}


def _prefix(result, q, region, starts, horizon, error, beta, base, treated):
    def leg(key, k, l):
        n = len(l)
        lifts, defects = zip(*[_common(row, l[i], q) for row, i in zip(k, q)])
        eta = max(defects)
        bound = ONE-(ONE-eta)**horizon
        fine = [_word_law(k, q, i, horizon) for i in range(len(k))]
        coarse = [_word_law(l, range(n), j, horizon) for j in range(n)]
        tv = []
        for i in starts:
            u, v = fine[i], coarse[q[i]]
            tv.append(sum(abs(u.get(w, ZERO)-v.get(w, ZERO)) for w in u.keys() | v.keys())/2)
        require(max(tv) <= bound, "prefix bound violated")

        def survival(words):
            return [sum((p for w, p in row.items() if all(region[j] for j in w)), ZERO)
                    for row in words]

        def discounted(field, kernel, labels):
            v = _probabilities(result[key][field], len(kernel))
            for i, value in enumerate(v):
                require(value == (ONE-beta+beta*_expect(kernel[i], v) if region[labels[i]] else ZERO),
                        "discounted survival equation violated")
            return v

        return dict(subkernel=list(lifts), eta=eta, prefix_tv=tv, bound=bound,
                    additive_bound=min(ONE, horizon*eta), fine=survival(fine), coarse=survival(coarse),
                    discounted_fine=discounted("discounted_fine", k, q),
                    discounted_coarse=discounted("discounted_coarse", l, range(n)),
                    discounted_bound=ONE-(ONE-beta)/(ONE-beta*(ONE-eta)))

    a, b = leg("baseline", *base), leg("treated", *treated)

    def margin(prefix):
        def effect(s, subset):
            return min(abs(x-y) for i, (x, y) in enumerate(zip(a[prefix+s], b[prefix+s])) if i in subset)
        fine = effect("fine", starts)
        coarse = effect("coarse", {q[i] for i in starts})
        delta = a[prefix+"bound"]+b[prefix+"bound"]
        require(abs(fine-coarse) <= delta, "margin discrepancy exceeds bound")
        return dict(fine=fine, coarse=coarse, lower=max(ZERO, fine-delta), positive=fine > delta)

    m = margin("")
    gate = all(p+error >= ONE for j, p in zip(q, a["fine"]) if region[j])
    budget = min(ONE, error+a["bound"])
    require(not gate or all(p+budget >= ONE for j, p in enumerate(a["coarse"]) if region[j]),
            "coarse survival below the certified floor")
    return dict(baseline=a, treated=b, margin=m, discounted_margin=margin("discounted_"),
                fine_persistent=gate, coarse_error=budget, transfer=gate and m["positive"])


def _partition(result, d, centers, index, anchor, p, q, supplied):
    n, m = len(p), len(centers)
    u, v = _push(p, index, m), _push(q, index, m)

    def witness(key, a, b):
        size = len(a)
        table = [_probabilities(row, size) for row in array(result[key], size)]
        require(all(sum(row) == x for row, x in zip(table, a)) and
                all(sum(col) == y for col, y in zip(zip(*table), b)), "wrong plan marginals")
        return table

    plan, lift = witness("plan", u, v), witness("lift", p, q)
    if supplied is not None:
        require(supplied == plan, "changed cell plan")
    else:
        common = list(map(min, u, v))
        excess = ONE-sum(common)
        for i, j in product(range(m), repeat=2):
            if i == j:
                require(plan[i][i] == common[i], "changed matched mass")
            else:
                require(plan[i][j]*excess == (u[i]-common[i])*(v[j]-common[j]), "wrong residual split")
    cell_cost = sum(plan[i][j]*d[centers[i]][centers[j]] for i, j in product(range(m), repeat=2))
    radial = sum((u[i]-v[i] if u[i] >= v[i] else v[i]-u[i])*d[c][anchor] for i, c in enumerate(centers))
    errors = [ZERO, ZERO]
    cost = ZERO
    for i, j in product(range(n), repeat=2):
        a, b = index[i], index[j]
        w = lift[i][j]
        require(w*u[a]*v[b] == plan[a][b]*p[i]*q[j], "incorrect conditional lift")
        cost += w*d[i][j]
        errors[0] += w*d[i][centers[a]]
        errors[1] += w*d[j][centers[b]]
    require(cost <= sum(errors)+cell_cost, "lift exceeded its cost bound")
    require(supplied is not None or cell_cost <= radial, "automatic plan exceeded radial bound")
    return dict(cells=[u, v], errors=errors, plan=plan, cell_cost=cell_cost, lift=lift,
                cost=cost, plan_bound=sum(errors)+cell_cost, anchor_bound=sum(errors)+radial)


def _discounted(result, q, score, beta, kind, pairs, base, treated, threshold):
    def witness(p, r, supplied):
        maximal, missing = _common(p, r, q)
        w = maximal if supplied is None else supplied
        require(sum(w) <= ONE-missing and all(w[i] <= p[i] for i in range(len(p))),
                "invalid retained fine mass")
        require(all(sum(w[i] for i, label in enumerate(q) if label == j) <= cap
                    for j, cap in enumerate(r)), "too much projected mass")
        return w

    common = [witness(p, r, w) for _, p, r, w in pairs]
    epsilon = [sum(x-y for x, y in zip(pair[1], w)) for pair, w in zip(pairs, common)]

    def check_values(raw, kernel, labels):
        # The sup-norm contraction has a unique fixed point for beta < 1.
        v = _probabilities(raw, len(kernel))
        for i, row in enumerate(kernel):
            target = score[labels[i]]
            require(v[i]-target == beta*(_expect(row, v)-target), "invalid discounted value")
        return v

    def leg(key, k, l, supplied, reports):
        rows = [witness(k[i], l[j], None if supplied is None else supplied[i])
                for i, j in enumerate(q)]
        eta = max(sum(x-y for x, y in zip(row, w)) for row, w in zip(k, rows))
        fv = check_values(result[key]["fine_values"], k, q)
        cv = check_values(result[key]["coarse_values"], l, range(len(l)))
        fine, coarse, reported, budgets = [], [], [], []
        report_error = ZERO
        for i, (_, p, r, _) in enumerate(pairs):
            fine.append(_expect(p, fv))
            coarse.append(_expect(r, cv))
            reported.append(coarse[i] if reports is None else reports[i])
            report_error = max(report_error, abs(coarse[i]-reported[i]))
            # beta*eta / (1-beta+beta*eta) charges future losses only on retained mass.
            budgets.append(epsilon[i]+sum(common[i])*beta*eta/(ONE-beta+beta*eta))
            require(abs(fine[i]-coarse[i]) <= budgets[i], "discounted error exceeds budget")
        return dict(subkernel=rows, eta=eta, fine_values=fv, coarse_values=cv,
                    fine=fine, coarse=coarse, reported=reported, budgets=budgets,
                    model_bound=max(budgets), reporting_bound=report_error)

    a, b = leg("baseline", *base), leg("treated", *treated)
    labels = [p[0] for p in pairs]
    profiles = {}
    for key in ("fine", "coarse", "reported"):
        effects = [abs(b[key][i]-a[key][i]) for i in range(len(pairs))]
        minimum = min(effects)
        profiles[key] = dict(effects=effects, margin=minimum,
                             minimizers=[labels[i] for i in range(len(pairs)) if effects[i] == minimum])
    f, c, r = (profiles[key]["margin"] for key in ("fine", "coarse", "reported"))
    model = sum(x["model_bound"] for x in (a, b))
    reporting = sum(x["reporting_bound"] for x in (a, b))
    require(abs(c-f) <= model and abs(r-c) <= reporting, "invalid margin bridge")
    total = model+reporting
    return dict(comparison=kind, labels=labels, common=common, epsilon=epsilon,
                baseline=a, treated=b, **profiles, model_bound=model,
                reporting_bound=reporting, total_bound=total,
                coarse_lower=max(ZERO, f-model), fine_lower=max(ZERO, r-total),
                above_threshold=r > total+threshold)


def _occupation(result, score, base, treated):
    def check(key, k):
        rho = ONE-min(sum(map(min, p, q)) for p in k for q in k)
        require(rho < 1, "failed strict contraction")
        pi = _probabilities(key["invariant"], len(score))
        require(sum(pi) == ONE and _advance(pi, k) == pi, "invalid invariant law")
        # Independent class test. Every nonempty closed set must contain all
        # positive invariant atoms, and those atoms must themselves be closed.
        n = len(pi)
        atoms = [i for i, p in enumerate(pi) if p]
        closed = [[i for i in range(n) if mask & (1 << i)] for mask in range(1, 1 << n)]
        closed = [s for s in closed if all(sum(k[i][j] for j in s) == ONE for i in s)]
        require(atoms in closed and all(set(atoms) <= set(s) for s in closed),
                "incorrect recurrent class")
        return dict(rho=rho, invariant=pi, recurrent=atoms, value=_expect(pi, score))

    legs = []
    for name, (k, l) in zip(("baseline", "treated"), (base, treated)):
        a = check(result[name]["reference"], k)
        b = check(result[name]["approximate"], l)
        delta = max(_positive_gap(p, q) for p, q in zip(k, l))
        gap = _positive_gap(b["invariant"], a["invariant"])
        budget = min(ONE, delta/(ONE-a["rho"]))
        require(gap <= budget, "invalid invariant perturbation bound")
        legs.append(dict(reference=a, approximate=b, defect=delta, distance=gap, budget=budget))

    a, b = legs
    ref = abs(a["reference"]["value"]-b["reference"]["value"])
    alt = abs(a["approximate"]["value"]-b["approximate"]["value"])
    cap = max(abs(x-y) for x in score for y in score)*(a["budget"]+b["budget"])
    require(abs(ref-alt) <= cap, "occupation bound violated")
    return dict(baseline=a, treated=b, reference_effect=ref, approximate_effect=alt,
                error_bound=cap, lower=max(ZERO, ref-cap), positive=ref > cap)


def verify(operation: str, subject: dict, result: dict) -> bool:
    routes = {"sequential_metric": (parse_metric, _sequential),
              "history_transport": (parse_history, _history),
              "projected_prefix": (parse_prefix, _prefix),
              "lipschitz_extension": (parse_lipschitz, _lipschitz),
              "partition_transport": (parse_partition, _partition),
              "discounted_projection": (parse_discounted, _discounted),
              "occupation_transport": (parse_occupation, _occupation)}
    try:
        parse, check = routes[operation]
        _same(result, check(result, *parse(subject)))
    except (AppError, KeyError, IndexError, TypeError, ArithmeticError, ValueError):
        return False
    return True
