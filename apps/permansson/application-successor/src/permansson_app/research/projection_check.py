"""Check both CQ-1 receipts, aggregate primitive rows and verify transfer bounds."""
from fractions import Fraction as Q
from ..finite_world import parse_finite_world
from ..identity import canonical_bytes
from ..receipts.cq1 import check_cq1


def _laws(raw, mapping):
    model = parse_finite_world(raw)
    states = [(s, w) for s in model.strategic for w in model.world]
    if len(states) != len(mapping):
        raise ValueError("Projection size does not match joint states")
    projected = []
    for s, w in states:
        law = [Q(0) for _ in range(max(mapping)+1)]
        for a in model.feasible[s, w]:
            q = model.alpha[s, w][model.actions.index(a)]
            for idx, (t, y) in enumerate(states):
                world = model.P[s, w, a][model.world.index(y)]
                update = model.U[s, w, a, y][model.strategic.index(t)]
                law[mapping[idx]] += q * world * update
        projected.append(law)
    return states, projected


def verify(operation, subject, result):
    if (operation != "projected_certificate" or set(subject) != {"fine", "coarse", "projection"}
            or type(result) is not dict or "fine" not in result or "coarse" not in result):
        return False
    for level in ("fine", "coarse"):
        check_cq1(subject[level], result[level])
    f, c = result["fine"], result["coarse"]
    if any(f[k] != c[k] for k in ("eta", "horizon", "intervention_target")):
        return False
    labels = subject["coarse"]["baseline"]["states"]
    indices = list(range(len(labels["world"])*len(labels["strategic"])))
    p = subject["projection"]
    if type(p) is not list or any(type(i) is not int for i in p) or sorted(set(p)) != indices:
        return False
    tv, budget = [], []
    for select in (lambda r: r["baseline"], lambda r: r["intervention"]["treated"]):
        fine, left = _laws(select(subject["fine"]), p)
        coarse, right = _laws(select(subject["coarse"]), indices)
        d = 1 - min(sum(min(u, v) for u, v in zip(l, right[i], strict=True))
                    for l, i in zip(left, p, strict=True))
        tv.append(str(d))
        loss = Q(0)
        for _ in range(f["horizon"]):
            loss += (1-loss)*d
        budget.append(loss)
    for k in ("region", "basin", "comparison", "property_set"):
        expected = {state for state, j in zip(fine, p) if list(coarse[j]) in c[k]}
        if expected != set(map(tuple, f[k])):
            return False
    floor = max(Q(0), Q(f["uniform_margin"]) - sum(budget))
    stay = max(Q(0), Q(f["min_region_survival"]) - budget[0])
    if Q(c["uniform_margin"]) < floor or Q(c["min_region_survival"]) < stay:
        return False
    return canonical_bytes(result) == canonical_bytes({
        "fine": f, "coarse": c, "row_tv": tv, "prefix_budget": list(map(str, budget)),
        "margin_floor": str(floor), "persistence_floor": str(stay)})
