"""Bounded input grammar for finite transport calculations. No solver code."""
from ..finite_world import exact_ratio


def require(test, message):
    if not test:
        raise ValueError(message)


def fields(obj, names):
    names = names.split()
    require(type(obj) is dict and len(obj) == len(names) and all(k in obj for k in names),
            "expected exactly " + ", ".join(names))
    return [obj[k] for k in names]


def array(v, n=None, limit=8):
    require(type(v) is list and (len(v) == n if n is not None else 1 <= len(v) <= limit),
            "invalid table dimension")
    return v


def number(x, prob=False):
    a = exact_ratio(x, probability=prob)
    require(str(a) == x and abs(a.numerator) <= 10000 and a.denominator <= 10000,
            "use a reduced fraction with numerator magnitude <= 10000 and denominator <= 10000")
    return a


def vector(v, n, prob=False):
    return [number(x, prob) for x in array(v, n)]


def law(v, n):
    row = vector(v, n, True)
    require(sum(row) == 1, "probabilities must sum to one")
    return row


def matrix(m, n, width):
    return [law(row, width) for row in array(m, n)]


def indices(raw, length, size):
    values = array(raw, length)
    require(all(type(i) is int and 0 <= i < size for i in values), "index outside declared set")
    return values


def flags(raw, n):
    mask = array(raw, n)
    require(all(type(x) is bool for x in mask), "expected a Boolean mask")
    return mask


def metric(raw, limit, pseudo=False):
    n = len(array(raw, limit=limit))
    d = [vector(row, n) for row in raw]
    for i, row in enumerate(d):
        require(row[i] == 0, "distance to self must vanish")
        for j, dist in enumerate(row):
            require(dist == d[j][i] and dist >= 0 and (pseudo or i == j or dist > 0),
                    "incompatible distance matrix")
            require(all(dist <= row[k] + d[k][j] for k in range(n)), "triangle inequality failed")
    return d


def parse_lipschitz(s):
    raw, centers, values, assignment, masses = fields(s, "distance centers values assignment law")
    d = metric(raw, 8, True)
    n = len(d)
    centers = indices(centers, None, n)
    f = vector(values, len(centers))
    for i, a in enumerate(centers):
        for j, b in enumerate(centers):
            require(abs(f[i]-f[j]) <= d[a][b], "incompatible center values")
    return d, centers, f, indices(assignment, n, len(centers)), law(masses, n)


def parse_metric(s):
    da, dx, ds, weights, left, right, plans = fields(
        s, "action_distance world_distance update_distance weights left right plans")
    distances = [metric(raw, 3) for raw in (da, dx, ds)]
    a, x, u = map(len, distances)
    weights = vector(weights, 2)
    require(min(weights) > 0, "strictly positive update and world weights required")

    def model(raw):
        alpha, world, update = fields(raw, "action world update")
        return [law(alpha, a)], matrix(world, a, x), matrix(update, a*x, u)

    if plans is not None:
        plans = [[[vector(row, k, True) for row in array(plan, k)] for plan in array(raw, count)]
                 for raw, k, count in zip(fields(plans, "action world update"), (a, x, u),
                                          (1, a*a, (a*x)**2))]
    return distances, weights, model(left), model(right), plans


def parse_history(s):
    sizes, maps, initial, target, base, treated, score, threshold = fields(
        s, "coarse_sizes maps fine_initial coarse_initial baseline treated score threshold")
    sizes = array(sizes, limit=7)
    require(all(type(n) is int and 1 <= n <= 4 for n in sizes), "coarse sizes must be 1..4")
    maps = [indices(array(row, limit=4), None, n) for row, n in zip(array(maps, len(sizes)), sizes)]
    fine = list(map(len, maps))
    steps = len(sizes)-1

    def leg(raw):
        f, c, g = fields(raw, "fine coarse good")
        return [(matrix(a, fine[t], fine[t+1]), matrix(b, sizes[t], sizes[t+1]), flags(mask, fine[t]))
                for t, (a, b, mask) in enumerate(zip(array(f, steps), array(c, steps), array(g, steps)))]

    return (maps, law(initial, fine[0]), law(target, sizes[0]), leg(base), leg(treated),
            vector(score, sizes[-1], True), number(threshold, True))


def parse_prefix(s):
    projection, region, starts, steps, err, beta, base, treated = fields(
        s, "map region starts horizon persistence_error discount baseline treated")
    n, m = len(array(projection, limit=4)), len(array(region, limit=4))
    q, region = indices(projection, n, m), flags(region, m)
    require(set(q) == set(range(m)), "projection must cover the coarse space")
    starts = indices(starts, None, n)
    require(len(starts) == len(set(starts)) and all(region[q[i]] for i in starts)
            and len({q[i] for i in starts}) >= 2, "need distinct starts in at least two region fibers")
    require(type(steps) is int and 0 <= steps <= 5, "horizon must be 0..5")
    beta = number(beta, True)
    require(beta < 1, "discount must be below one")

    def pair(raw):
        left, right = fields(raw, "fine coarse")
        return matrix(left, n, n), matrix(right, m, m)

    return q, region, starts, steps, number(err, True), beta, pair(base), pair(treated)


def parse_occupation(s):
    score, base, treated = fields(s, "score baseline treated")
    n = len(array(score, limit=5))

    def pair(raw):
        return tuple(matrix(kernel, n, n) for kernel in fields(raw, "reference approximate"))

    return vector(score, n, True), pair(base), pair(treated)


def parse_partition(s):
    raw, centers, assignment, anchor, p, q, witness = fields(
        s, "distance centers assignment anchor left right plan")
    d = metric(raw, 8, True)
    n = len(d)
    centers = indices(centers, None, n)
    m = len(centers)
    require(type(anchor) is int and 0 <= anchor < n, "invalid anchor")
    if witness is not None:
        witness = [vector(row, m, True) for row in array(witness, m)]
    return d, centers, indices(assignment, n, m), anchor, law(p, n), law(q, n), witness


def parse_discounted(s):
    projection, score, beta, kind, pairs, base, treated, threshold = fields(
        s, "map score discount comparison pairs baseline treated threshold")
    n, m = len(array(projection, limit=5)), len(array(score, limit=5))
    q = indices(projection, n, m)
    beta = number(beta, True)
    require(beta < 1, "discount must be below one")
    require(kind in ("laws", "points"), "use laws or points for the comparison")
    family = []
    labels = set()
    for pair in array(pairs):
        label, p, r, common = fields(pair, "label fine coarse common")
        require(type(label) is str and len(label) <= 24 and label.isascii()
                and label.isidentifier() and label not in labels, "need unique short ASCII labels")
        labels.add(label)
        p, r = law(p, n), law(r, m)
        if common is not None:
            common = vector(common, n, True)
        if kind == "points":
            require(1 in p and r[q[p.index(1)]] == 1 and (common is None or common == p),
                    "point comparisons need matched Dirac laws and full initial retention")
        family.append((label, p, r, common))

    def leg(raw):
        k, l, witness, reported = fields(raw, "fine coarse subkernel reported")
        if witness is not None:
            witness = [vector(row, n, True) for row in array(witness, n)]
        if reported is not None:
            reported = vector(reported, len(family), True)
        return matrix(k, n, n), matrix(l, m, m), witness, reported

    return q, vector(score, m, True), beta, kind, family, leg(base), leg(treated), number(threshold, True)
