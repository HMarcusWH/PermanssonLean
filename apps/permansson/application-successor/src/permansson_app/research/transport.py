"""Finite conditional transport, approximate projections and occupation estimates."""
from fractions import Fraction as F
from itertools import product

from .transport_common import (parse_discounted, parse_history, parse_lipschitz, parse_metric, parse_occupation,
                               parse_partition, parse_prefix, require)

OPERATIONS = {
    "sequential_metric": ("Compose action, world and update couplings with weighted costs.", ["12.3"]),
    "history_transport": ("Bound actual projected histories by local visits and retained mass.",
                          ["13.1", "13.2", "16.3"]),
    "projected_prefix": ("Compare complete prefixes, persistence and discounted survival.", ["16.2"]),
    "lipschitz_extension": ("Extend center scores and bound quantization error.", ["H.2"]),
    "partition_transport": ("Lift a finite cell plan and check quantization costs.", ["H.3"]),
    "discounted_projection": ("Bound infinite discounted projected scores for labelled initial laws.",
                              ["16.2", "16.3"]),
    "occupation_transport": ("Compare four strictly contracting finite occupation laws.", ["14.2", "15.1", "15.2"]),
}

EXAMPLES = {
    "sequential_metric": {
        "action_distance": [["0","1"],["1","0"]], "world_distance": [["0","2"],["2","0"]],
        "update_distance": [["0","1"],["1","0"]], "weights": ["2","1"], "plans": None,
        "left": {"action": ["1","0"], "world": [["1","0"],["0","1"]],
                 "update": [["1","0"],["0","1"],["0","1"],["1","0"]]},
        "right": {"action": ["3/4","1/4"], "world": [["1","0"],["0","1"]],
                  "update": [["1","0"],["0","1"],["0","1"],["1","0"]]}},
    "history_transport": {
        "coarse_sizes": [2,2,2], "maps": [[0,1],[0,0,1],[1,0]],
        "fine_initial": ["1","0"], "coarse_initial": ["19/20","1/20"],
        "baseline": {"fine": [[["99/100","0","1/100"],["0","0","1"]],
                              [["0","1"],["0","1"],["1","0"]]],
                     "coarse": [[["99/100","1/100"],["0","1"]],[["1","0"],["1","0"]]],
                     "good": [[True,True],[True,True,False]]},
        "treated": {"fine": [[["1/2","0","1/2"],["0","0","1"]],
                             [["0","1"],["0","1"],["1","0"]]],
                    "coarse": [[["1/2","1/2"],["0","1"]],[["1","0"],["0","1"]]],
                    "good": [[True,True],[True,True,False]]},
        "score": ["0","1"], "threshold": "1/4"},
    "projected_prefix": {
        "map": [0,0,1,2], "region": [True,True,False], "starts": [0,1,2],
        "horizon": 2, "persistence_error": "1/5", "discount": "1/2",
        "baseline": {"fine": [["1","0","0","0"],["0","9/10","0","1/10"],
                              ["0","0","1","0"],["0","0","0","1"]],
                     "coarse": [["1","0","0"],["0","1","0"],["0","0","1"]]},
        "treated": {"fine": [["0","0","0","1"],["0","0","0","1"],
                             ["0","0","0","1"],["0","0","0","1"]],
                    "coarse": [["0","0","1"],["0","0","1"],["0","0","1"]]}},
    "lipschitz_extension": {
        "distance": [["0","1","3"],["1","0","2"],["3","2","0"]],
        "centers": [0,1], "values": ["-1/4","1/2"], "assignment": [0,1,1],
        "law": ["1/4","1/4","1/2"]},
    "partition_transport": {
        "distance": [["0","1","3"],["1","0","2"],["3","2","0"]],
        "centers": [0,2,1], "assignment": [0,0,1], "anchor": 0,
        "left": ["1/4","1/2","1/4"], "right": ["1/4","0","3/4"], "plan": None},
    "discounted_projection": {
        "map": [0,0,1], "score": ["0","1"], "discount": "1/3", "threshold": "0",
        "comparison": "laws",
        "pairs": [{"label": "first", "fine": ["1","0","0"], "coarse": ["4/5","1/5"],
                   "common": ["4/5","0","0"]},
                  {"label": "second", "fine": ["0","1/2","1/2"], "coarse": ["1/2","1/2"],
                   "common": None}],
        "baseline": {"fine": [["1","0","0"],["0","1","0"],["1","0","0"]],
                     "coarse": [["3/4","1/4"],["1","0"]],
                     "subkernel": [["3/4","0","0"],["0","3/4","0"],["1","0","0"]],
                     "reported": ["1/5","2/5"]},
        "treated": {"fine": [["0","0","1"],["0","0","1"],["0","0","1"]],
                    "coarse": [["0","1"],["0","1"]], "subkernel": None, "reported": None}},
    "occupation_transport": {
        "score": ["0","1"],
        "baseline": {"reference": [["1","0"],["1/2","1/2"]],
                     "approximate": [["9/10","1/10"],["1/2","1/2"]]},
        "treated": {"reference": [["1/2","1/2"],["0","1"]],
                    "approximate": [["1/2","1/2"],["1/10","9/10"]]}}
}
Z, O = F(0), F(1)


def _wire(x):
    if isinstance(x, F):
        return str(x)
    if isinstance(x, list):
        return [_wire(v) for v in x]
    if isinstance(x, dict):
        return {k: _wire(v) for k, v in x.items()}
    return x


def _dot(p, q):
    return sum((x*y for x, y in zip(p, q)), Z)


def _step(p, matrix):
    return [_dot(p, col) for col in zip(*matrix)]


def _tv(p, q):
    return sum(abs(x-y) for x, y in zip(p, q))/2


def _extension(d, centers, f, assignment, mu):
    radius = sum(map(abs, f))
    raw = [min(row[c]+v for c, v in zip(centers, f)) for row in d]
    clipped = [max(-radius, min(radius, y)) for y in raw]
    errors = [abs(y-f[i]) for y, i in zip(clipped, assignment)]
    costs = [row[centers[i]] for row, i in zip(d, assignment)]
    return dict(radius=radius, raw=raw, extension=clipped, errors=errors, costs=costs,
                mean_error=_dot(mu, errors), mean_bound=_dot(mu, costs))


def _plan(p, q):
    # With at most three points the two disjoint residual supports cannot both split.
    d = [min(x, y) for x, y in zip(p, q)]
    total = O-sum(d)
    return [[d[i] if i == j else (x-d[i])*(y-d[j])/total if total else Z
             for j, y in enumerate(q)] for i, x in enumerate(p)]


def _cost(plan, d):
    return sum(_dot(row, costs) for row, costs in zip(plan, d))


def _sequential(distances, weights, left, right, plans):
    da, dx, ds = distances
    na, nx, ns = map(len, distances)
    a, b = weights
    errors = [max(_cost(_plan(p, q), d) for p, q in zip(l, r))
              for l, r, d in zip(left, right, distances)]
    delta_a, delta_p, delta_u = errors
    cp = ca = cx = Z
    for i, j in product(range(na), repeat=2):
        if i != j:
            cp = max(cp, _cost(_plan(right[1][i], right[1][j]), dx)/da[i][j])
        for x, y in product(range(nx), repeat=2):
            u = _cost(_plan(right[2][i*nx+x], right[2][j*nx+y]), ds)
            if x == y and i != j:
                ca = max(ca, u/da[i][j])
            if i == j and x != y:
                cx = max(cx, u/dx[x][y])

    if plans is None:
        plans = [[_plan(p, q) for p in l for q in r] for l, r in zip(left, right)]
    for l, r, family in zip(left, right, plans):
        for (p, q), plan in zip(product(l, r), family):
            require(list(map(sum, plan)) == p and list(map(sum, zip(*plan))) == q,
                    "invalid conditional plan marginals")

    alpha, world, update = plans
    ac = _cost(alpha[0], da)
    require(ac <= delta_a, "action plan exceeds its cost budget")
    joint = [[Z]*(nx*ns) for _ in range(nx*ns)]
    pc = uc = Z
    for i, j in product(range(na), repeat=2):
        pm = world[i*na+j]
        cost = _cost(pm, dx)
        require(cost <= delta_p+cp*da[i][j], "world plan exceeds its conditional budget")
        pc += alpha[0][i][j]*cost
        for x, y in product(range(nx), repeat=2):
            um = update[(i*nx+x)*na*nx+j*nx+y]
            cost = _cost(um, ds)
            require(cost <= delta_u+ca*da[i][j]+cx*dx[x][y], "update plan exceeds its conditional budget")
            mass = alpha[0][i][j]*pm[x][y]
            uc += mass*cost
            for s, t in product(range(ns), repeat=2):
                joint[s*nx+x][t*nx+y] += mass*um[s][t]
    bound = a*delta_u+(a*cx+b)*delta_p+(a*ca+(a*cx+b)*cp)*delta_a
    return dict(errors=errors, sensitivity=[cp, ca, cx], costs=[ac, pc, uc],
                plans=dict(action=alpha, world=world, update=update), coupling=joint,
                left=list(map(sum, joint)), right=list(map(sum, zip(*joint))),
                weighted_cost=a*uc+b*pc, weighted_bound=bound, max_metric_bound=bound/min(a, b))


def _project(p, q, m):
    out = [Z]*m
    for mass, j in zip(p, q):
        out[j] += mass
    return out


def _overlap(p, target, q):
    pushed = _project(p, q, len(target))
    scale = [min(O, y/x) if x else Z for x, y in zip(pushed, target)]
    return [v*scale[i] for v, i in zip(p, q)]


def _history(maps, initial, target, base, treated, score, threshold):
    def trace(steps):
        mu, nu = initial, target
        shared = _overlap(mu, nu, maps[0])
        retained = sum(shared)
        eps = local = visits = O-retained
        rows = []
        for t, (k, l, good) in enumerate(steps):
            lifts = [_overlap(row, l[i], maps[t+1]) for row, i in zip(k, maps[t])]
            defects = [O-sum(row) for row in lifts]
            bad = sum((p for p, ok in zip(mu, good) if not ok), Z)
            eta = max((x for x, ok in zip(defects, good) if ok), default=Z)
            mean = _dot(mu, defects)
            local = min(O, local+mean)
            visits = min(O, visits+eta*(O-bad)+bad)
            retained *= O-max(defects)
            mu, nu, shared = _step(mu, k), _step(nu, l), _step(shared, lifts)
            pushed = _project(mu, maps[t+1], len(nu))
            rows.append(dict(defects=defects, good_max=eta, bad_mass=bad, mean_defect=mean,
                             fine=mu, coarse=nu, shared=shared, tv=_tv(pushed, nu),
                             local_bound=local, visit_bound=visits, product_bound=O-retained))
        p = _project(mu, maps[-1], len(nu))
        return dict(initial_tv=eps, steps=rows, fine_score=_dot(p, score), coarse_score=_dot(nu, score),
                    budget=min(local, O-sum(shared)))

    out = [trace(base), trace(treated)]
    fine = abs(out[0]["fine_score"]-out[1]["fine_score"])
    coarse = abs(out[0]["coarse_score"]-out[1]["coarse_score"])
    lower = max(Z, fine-sum(leg["budget"] for leg in out))
    return dict(baseline=out[0], treated=out[1], fine_effect=fine, coarse_effect=coarse,
                lower=lower, above_threshold=lower > threshold)


def _solve(rows, rhs):
    a = [r+[v] for r, v in zip(rows, rhs)]
    for i in range(len(a)):
        j = next(k for k in range(i, len(a)) if a[k][i])
        a[i], a[j] = a[j], a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for k, row in enumerate(a):
            if k != i:
                a[k] = [x-row[i]*y for x, y in zip(row, a[i])]
    return [row[-1] for row in a]


def _prefix(q, region, starts, horizon, error, beta, base, treated):
    def leg(k, l):
        lifts = [_overlap(row, l[i], q) for row, i in zip(k, q)]
        eta = O-min(map(sum, lifts))

        def survival(kernel, mask):
            v = list(map(F, mask))
            for _ in range(horizon):
                v = [ok*_dot(row, v) for ok, row in zip(mask, kernel)]
            equations = [[F(i == j)-beta*p*mask[i] for j, p in enumerate(row)]
                         for i, row in enumerate(kernel)]
            return v, _solve(equations, [(O-beta)*ok for ok in mask])

        def words(kernel, mapping, start):
            paths = {(start,): O}
            for _ in range(horizon):
                paths = {path+(j,): mass*p for path, mass in paths.items()
                         for j, p in enumerate(kernel[path[-1]]) if p}
            out = {}
            for path, p in paths.items():
                key = tuple(mapping[i] for i in path)
                out[key] = out.get(key, Z)+p
            return out

        tv = []
        for i in starts:
            fine = words(k, q, i)
            coarse = words(l, range(len(l)), q[i])
            tv.append(O-sum(min(p, coarse.get(path, Z)) for path, p in fine.items()))
        sf, df = survival(k, [region[j] for j in q])
        sc, dc = survival(l, region)
        return dict(subkernel=lifts, eta=eta, prefix_tv=tv, bound=O-(O-eta)**horizon,
                    additive_bound=min(O, horizon*eta), fine=sf, coarse=sc,
                    discounted_fine=df, discounted_coarse=dc,
                    discounted_bound=beta*eta/(O-beta+beta*eta))

    a, b = leg(*base), leg(*treated)

    def margin(prefix):
        f = min(abs(a[prefix+"fine"][i]-b[prefix+"fine"][i]) for i in starts)
        c = min(abs(a[prefix+"coarse"][q[i]]-b[prefix+"coarse"][q[i]]) for i in starts)
        lo = max(Z, f-a[prefix+"bound"]-b[prefix+"bound"])
        return dict(fine=f, coarse=c, lower=lo, positive=lo > 0)

    fine_gate = min(a["fine"][i] for i, j in enumerate(q) if region[j]) >= O-error
    m = margin("")
    return dict(baseline=a, treated=b, margin=m, discounted_margin=margin("discounted_"),
                fine_persistent=fine_gate, coarse_error=min(O, error+a["bound"]),
                transfer=fine_gate and m["positive"])


def _partition(d, centers, index, anchor, p, q, plan):
    m = len(centers)
    u, v = _project(p, index, m), _project(q, index, m)
    if plan is None:
        plan = _plan(u, v)
    require(list(map(sum, plan)) == u and list(map(sum, zip(*plan))) == v, "wrong cell marginals")
    costs = [d[i][centers[c]] for i, c in enumerate(index)]
    errors = [_dot(mu, costs) for mu in (p, q)]
    cell_cost = _cost(plan, [[d[i][j] for j in centers] for i in centers])
    anchor_cost = sum(d[anchor][c]*abs(x-y) for c, x, y in zip(centers, u, v))
    lift = [[plan[a][b]*p[i]*q[j]/(u[a]*v[b]) if u[a] and v[b] else Z
             for j, b in enumerate(index)] for i, a in enumerate(index)]
    return dict(cells=[u, v], errors=errors, plan=plan, cell_cost=cell_cost, lift=lift,
                cost=_cost(lift, d), plan_bound=sum(errors)+cell_cost,
                anchor_bound=sum(errors)+anchor_cost)


def _discounted(q, score, beta, kind, pairs, base, treated, threshold):
    def retained(p, r, supplied):
        if supplied is None:
            return _overlap(p, r, q)
        require(all(x <= y for x, y in zip(supplied, p)), "fine domination failed")
        require(all(x <= y for x, y in zip(_project(supplied, q, len(r)), r)),
                "projected domination failed")
        return supplied

    common = [retained(p, r, w) for _, p, r, w in pairs]
    epsilon = [O-sum(row) for row in common]

    def value(kernel, reward):
        matrix = [[F(i == j)-beta*x for j, x in enumerate(row)] for i, row in enumerate(kernel)]
        return _solve(matrix, [(O-beta)*v for v in reward])

    def leg(k, l, witness, reports):
        rows = [retained(row, l[q[i]], None if witness is None else witness[i])
                for i, row in enumerate(k)]
        eta = O-min(map(sum, rows))
        fv = value(k, [score[i] for i in q])
        cv = value(l, score)
        fine = [_dot(p, fv) for _, p, _, _ in pairs]
        coarse = [_dot(r, cv) for _, _, r, _ in pairs]
        reported = coarse if reports is None else reports
        errors = [abs(x-y) for x, y in zip(reported, coarse)]
        budgets = [O-(O-e)*(O-beta)/(O-beta*(O-eta)) for e in epsilon]
        return dict(subkernel=rows, eta=eta, fine_values=fv, coarse_values=cv,
                    fine=fine, coarse=coarse, reported=reported, budgets=budgets,
                    model_bound=max(budgets), reporting_bound=max(errors))

    a, b = leg(*base), leg(*treated)
    labels = [p[0] for p in pairs]

    def profile(field):
        effects = [abs(x-y) for x, y in zip(a[field], b[field])]
        margin = min(effects)
        return dict(effects=effects, margin=margin,
                    minimizers=[label for label, x in zip(labels, effects) if x == margin])

    fine, coarse, reported = map(profile, ("fine", "coarse", "reported"))
    model = a["model_bound"]+b["model_bound"]
    reporting = a["reporting_bound"]+b["reporting_bound"]
    lower = max(Z, reported["margin"]-model-reporting)
    return dict(comparison=kind, labels=labels, common=common, epsilon=epsilon,
                baseline=a, treated=b, fine=fine, coarse=coarse, reported=reported,
                model_bound=model, reporting_bound=reporting, total_bound=model+reporting,
                coarse_lower=max(Z, fine["margin"]-model), fine_lower=lower,
                above_threshold=lower > threshold)


def _occupation(score, base, treated):
    def invariant(k):
        n = len(k)
        rho = max(_tv(p, q) for p in k for q in k)
        require(rho < 1, "all four kernels must contract strictly")
        rows = [[k[j][i]-F(i == j) for j in range(n)] for i in range(n-1)]
        pi = _solve(rows+[[O]*n], [Z]*(n-1)+[O])
        # A closed irreducible support reached from every start is exactly one class.
        reach = [{i} | {j for j, p in enumerate(row) if p} for i, row in enumerate(k)]
        for j in range(n):
            for row in reach:
                if j in row:
                    row.update(reach[j])
        support = {i for i, p in enumerate(pi) if p > 0}
        require(all(support <= row for row in reach) and all(reach[i] == support for i in support),
                "invariant support is not the unique closed class")
        return dict(rho=rho, invariant=pi, recurrent=sorted(support), value=_dot(pi, score))

    legs = []
    for k, l in (base, treated):
        a, b = invariant(k), invariant(l)
        delta = max(_tv(p, q) for p, q in zip(k, l))
        legs.append(dict(reference=a, approximate=b, defect=delta,
                         distance=_tv(a["invariant"], b["invariant"]),
                         budget=min(O, delta/(O-a["rho"]))))
    ref, alt = [abs(legs[0][s]["value"]-legs[1][s]["value"]) for s in ("reference", "approximate")]
    bound = sum(leg["budget"] for leg in legs)*(max(score)-min(score))
    return dict(baseline=legs[0], treated=legs[1], reference_effect=ref, approximate_effect=alt,
                error_bound=bound, lower=max(Z, ref-bound), positive=ref > bound)


def compute(operation: str, subject: dict) -> dict:
    if type(operation) is not str or operation not in OPERATIONS:
        raise ValueError("unknown transport operation")
    parse, run = {"sequential_metric": (parse_metric, _sequential),
                  "history_transport": (parse_history, _history),
                  "projected_prefix": (parse_prefix, _prefix),
                  "lipschitz_extension": (parse_lipschitz, _extension),
                  "partition_transport": (parse_partition, _partition),
                  "discounted_projection": (parse_discounted, _discounted),
                  "occupation_transport": (parse_occupation, _occupation)}[operation]
    return _wire(run(*parse(subject)))
