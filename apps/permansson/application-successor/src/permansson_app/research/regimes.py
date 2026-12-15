"""Finite discrete GR and permanent-truth PR for declared strategic interventions."""
from fractions import Fraction
from itertools import combinations

from ..engines.occupation import compute_occupation
from ..finite_world import induced_kernel
from .regimes_common import parse_signatures, parse_study


OPERATIONS = {
    "regime_boolean": ("Test exact, confirmatory and grounded Boolean regimes for one protocol",
                       ["4.1", "4.2", "5.1", "5.2", "8.1", "8.2"]),
    "regime_family": ("Find common uniform witnesses in a frozen finite intervention family",
                      ["4.2", "5.1", "5.2", "8.2"]),
    "regime_signature": ("Compare baseline and label-matched intervention kernels and supports",
                         ["5.4", "8.3"]),
}


def _example(destinations):
    states = ["low", "high"]
    return {
        "format": "Permansson.App.FiniteStrategicWorld.v1",
        "states": {"strategic": states, "world": ["x"], "actions": ["a"]},
        "feasible": [{"s": s, "x": "x", "actions": ["a"]} for s in states],
        "alpha": [{"s": s, "x": "x", "weights": {"a": "1"}} for s in states],
        "P": [{"s": s, "x": "x", "a": "a", "weights": {"x": "1"}} for s in states],
        "U": [{"s": s, "x": "x", "a": "a", "xp": "x",
               "weights": {sp: str(int(sp == dest)) for sp in states}}
              for s, dest in zip(states, destinations, strict=True)],
    }


def _trial():
    return {"baseline": _example(["high", "low"]), "region": [0, 1], "basin": [0, 1],
            "comparison": [0, 1], "descriptor": [False, True],
            "target_true_mass": "1/2", "observation": ["cold", "warm"]}


def _family(dest="high"):
    return [{"label": "keep", "target": "U", "treated": _example(["low", "high"])},
            {"label": "reset", "target": "U", "treated": _example([dest, dest])}]


EXAMPLES = {
    "regime_boolean": {**_trial(), "intervention": {"target": "U", "treated": _example(["high", "high"])}},
    "regime_family": {**_trial(), "family": _family(), "mixture": ["1/4", "3/4"]},
    "regime_signature": {
        "descriptor": [False, True],
        "left": {"baseline": _example(["high", "low"]), "family": _family()},
        "right": {"baseline": _example(["high", "low"]), "family": _family("low")},
    },
}


def _tail(occ, bits):
    good = [j for j, g in enumerate(occ["bottom_classes"]) if all(bits[i] for i in g)]
    return [sum(Fraction(row[j]) for j in good) for row in occ["absorption_weights"]]


def _diff(a, b, bits, base=None):
    rows = list(zip(induced_kernel(a), induced_kernel(b), strict=True))
    data = {"different_rows": [i for i, (x, y) in enumerate(rows) if x != y],
            "different_support": [i for i, (x, y) in enumerate(rows)
                                  if any(bool(p) != bool(q) for p, q in zip(x, y))]}
    for side, model in (("left", a), ("right", b)):
        values = _tail(compute_occupation(model), bits)
        data[side + "_tail"] = list(map(str, values))
        if base:
            initial = map(Fraction, base[side + "_tail"])
            data[side + "_effects"] = [str(abs(p - q)) for p, q in zip(initial, values)]
    return data


def _signature(subject):
    a, b, left, right, bits = parse_signatures(subject)
    base = _diff(a, b, bits)
    members = [{"label": k, "same_target": left[k].target == right[k].target,
                **_diff(left[k].world, right[k].world, bits, base)} for k in sorted(left)]
    match = not base["different_rows"] and all(not m["different_rows"] for m in members)
    return {"baseline": base, "members": members, "signature_match": match,
            "intervention_compatible": match and all(m["same_target"] for m in members)}


def _chain(study, model):
    occ = compute_occupation(model)
    groups = occ["bottom_classes"]
    weights = [list(map(Fraction, row)) for row in occ["absorption_weights"]]
    reach = [j for j in range(len(groups)) if any(weights[i][j] for i in study.basin)]
    masses = [sum(Fraction(p) for p, i in zip(row, g) if study.bits[i])
              for g, row in zip(groups, occ["stationary_laws"])]
    tail = _tail(occ, study.bits)
    witnesses = [next(i for i in study.basin if weights[i][j]) for j in reach]
    return {"occupation": occ, "stationary_true_mass": list(map(str, masses)),
            "reachable_classes": reach, "witness_starts": witnesses,
            "tail_probability": list(map(str, tail))}, tail


def _grounding(study):
    labels = study.observation
    codes = [(i in study.region, b) for i, b in enumerate(study.bits)]
    conflicts = [[i, j] for i, j in combinations(range(len(labels)), 2)
                 if labels[i] == labels[j] and codes[i] != codes[j]]
    decoder = [{"label": label, "in_region": inside, "truth": bit}
               for label, (inside, bit) in sorted(dict(zip(labels, codes)).items())]
    return {"conflicts": conflicts, "decoder": None if conflicts else decoder}


def _baseline(study, chain):
    kernel = induced_kernel(study.base)
    n = len(kernel)
    groups = chain["occupation"]["bottom_classes"]
    masses = list(map(Fraction, chain["stationary_true_mass"]))
    observed = sorted({masses[j] for j in chain["reachable_classes"]})
    wrong = [groups[j] for j in chain["reachable_classes"] if masses[j] != study.target]
    leaks = [[i, j] for i in study.region for j in range(n) if j not in study.region and kernel[i][j]]
    varied = len({study.bits[i] for i in study.region}) == 2
    exact = varied and not leaks and not wrong

    def advance(v):
        return [sum(p * x for p, x in zip(row, v)) for row in kernel]

    # Backward propagation of observables. The extra step supplies n differences.
    laws = [list(map(int, study.bits))]
    for _ in range(n + 1):
        laws.append(advance(laws[-1]))
    columns = list(zip(*laws[1:]))
    spans = [max(columns[i]) - min(columns[i]) for i in study.basin]
    witnesses = [[columns[i].index(min(columns[i])) + 1, columns[i].index(max(columns[i])) + 1]
                 if d else None for i, d in zip(study.basin, spans)]
    contrast = next(([i, t, str(v[i])] for t, v in enumerate(laws) for i in study.basin
                     if v[i] != laws[0][study.basin[0]]), None)
    recurrent = {i for g in groups for i in g}
    entry = [int(i in recurrent) for i in range(n)]
    distances = [0 if val else None for val in entry]
    for step in range(1, n + 1):
        entry = advance(entry)
        for i, p in enumerate(entry):
            if p and distances[i] is None:
                distances[i] = step
    paths = []
    for i in range(n):
        path = [i]
        while distances[path[-1]]:
            k = path[-1]
            path.append(next(j for j, p in enumerate(kernel[k])
                             if p and distances[j] == distances[k] - 1))
        paths.append(path)
    return {
        "region_varies": varied, "leaking_edges": leaks, "wrong_target_classes": wrong,
        "sharp_true_masses": list(map(str, observed)),
        "no_common_target": len(observed) > 1,
        "exact_gr": exact, "descriptor_contrast": contrast,
        "confirmatory_gr": exact and contrast is not None,
        "positive_time_spreads": list(map(str, spans)), "forward_rich": any(spans),
        "uniform_forward_rich": all(spans), "positive_time_pairs": witnesses,
        "persistent_mass": str(min(min(p, 1 - p) for p in observed)),
        "entry_paths": paths, "entry_horizon": n, "uniform_entry_lower_bound": str(min(entry)),
    }


def compute(operation: str, subject: dict) -> dict:
    if operation == "regime_signature":
        return _signature(subject)
    study = parse_study(operation, subject)
    base, prior = _chain(study, study.base)
    gates = _baseline(study, base)
    grounding = _grounding(study)
    protocols = []
    margins = {}
    for member in study.members:
        chain, after = _chain(study, member.world)
        effects = {i: abs(prior[i] - after[i]) for i in study.comparison}
        margin = margins[member.label] = min(effects.values())
        pr = gates["exact_gr"] and margin > 0
        confirm = gates["confirmatory_gr"] and pr
        item = {
            "label": member.label, "target": member.target, "treated": chain,
            "effects": list(map(str, effects.values())), "minimum_effect": str(margin),
            "minimizers": [i for i in effects if effects[i] == margin],
            "zero_starts": [i for i in effects if effects[i] == 0],
            "uniform_relative_pr": pr, "confirmatory_uniform_relative_pr": confirm,
            "grounded_confirmatory_uniform_relative_pr": confirm and not grounding["conflicts"],
        }
        if gates["exact_gr"]:
            # Under GR the baseline tail is identically 1 or identically 0 on the basin.
            item["opposing_classes"] = [j for j, p in enumerate(chain["stationary_true_mass"])
                                        if (p == "1") != (study.target == 1)]
        if study.mixture:
            item["mixture_effect"] = str(abs(sum(w * (prior[i] - after[i])
                                                   for i, w in zip(study.comparison, study.mixture))))
        protocols.append(item)
    return {
        "baseline": base, "gates": gates, "grounding": grounding, "protocols": protocols,
        "best_margin_labels": [k for k, v in margins.items() if v == max(margins.values())],
        "uniform_witnesses": [p["label"] for p in protocols if p["uniform_relative_pr"]],
        "grounded_witnesses": [p["label"] for p in protocols if p["grounded_confirmatory_uniform_relative_pr"]],
    }
