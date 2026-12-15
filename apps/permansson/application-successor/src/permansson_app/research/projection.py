"""Re-evaluate a finite constitutive certificate after a supplied projection."""
from fractions import Fraction as Q
from ..engines.cq1 import parse_cq1, propose_cq1
from ..finite_world import induced_kernel

OPERATIONS = {
    "projected_certificate": (
        "Check persistence and strategic effects independently on fine and coarse worlds.",
        ["12.1", "16.2"]),
}


def _example(labels, destination):
    def world(action):
        return {
            "format": "Permansson.App.FiniteStrategicWorld.v1",
            "states": {"strategic": ["s"], "world": labels, "actions": ["stay", "move"]},
            "feasible": [{"s": "s", "x": x, "actions": ["stay", "move"]} for x in labels],
            "alpha": [{"s": "s", "x": x, "weights":
                       {a: str(int(a == action)) for a in ("stay", "move")}} for x in labels],
            "P": [{"s": "s", "x": x, "a": a,
                   "weights": {y: str(int(y == (x if a == "stay" else destination))) for y in labels}}
                  for x in labels for a in ("stay", "move")],
            "U": [{"s": "s", "x": x, "a": a, "xp": y, "weights": {"s": "1"}}
                  for x in labels for a in ("stay", "move") for y in labels],
        }
    region = [["s", x] for x in labels[:-1]]
    return {"format": "Permansson.App.FiniteCQ1Request.v1", "baseline": world("stay"),
            "intervention": {"target": "alpha", "treated": world("move")},
            "region": region, "basin": region, "comparison": region, "property_set": region,
            "horizon": 2, "eta": "0"}


EXAMPLES = {"projected_certificate": {
    "fine": _example(["a", "b", "c", "out"], "out"),
    "coarse": _example(["ab", "c", "out"], "out"), "projection": [0, 0, 1, 2]}}


def compute(operation, subject):
    if operation not in OPERATIONS or type(subject) is not dict or set(subject) != set(EXAMPLES[operation]):
        raise ValueError("Expected fine and coarse CQ-1 requests and a projection")
    f, c = (parse_cq1(subject[key]) for key in ("fine", "coarse"))
    p = subject["projection"]
    m = len(c[3])
    if (type(p) is not list or len(p) != len(f[3]) or any(type(i) is not int for i in p)
            or set(p) != set(range(m))):
        raise ValueError("Expected a total surjection onto the coarse joint states")
    if f[2]["target"] != c[2]["target"] or f[8:] != c[8:]:
        raise ValueError("Both comparisons require the same target, horizon and persistence budget")
    for k in (4, 5, 6, 7):
        if any((y in f[k]) != (c[3][p[i]] in c[k]) for i, y in enumerate(f[3])):
            raise ValueError("Region, basin, comparison and property must be full inverse images")

    bounds = []
    for a, b in zip(f[:2], c[:2]):
        coarse = induced_kernel(b)
        distances = []
        for i, row in enumerate(induced_kernel(a)):
            mass = [Q(0)] * m
            for j, value in zip(p, row, strict=True):
                mass[j] += value
            distances.append(sum(abs(x - y) for x, y in zip(mass, coarse[p[i]], strict=True)) / 2)
        bounds.append(max(distances))
    losses = [1 - (1 - d) ** f[8] for d in bounds]
    fine, coarse = (propose_cq1(subject[k]) for k in ("fine", "coarse"))
    return {"fine": fine, "coarse": coarse, "row_tv": list(map(str, bounds)),
            "prefix_budget": list(map(str, losses)),
            "margin_floor": str(max(Q(), Q(fine["uniform_margin"]) - sum(losses))),
            "persistence_floor": str(max(Q(), Q(fine["min_region_survival"]) - losses[0]))}
