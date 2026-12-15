"""Consume class certificates and check the decisions by forward distributions."""
from fractions import Fraction

from ..errors import AppError
from ..finite_world import exact_result
from ..receipts.occupation import _actual_matrix, _closed_communicating, check_occupation
from .regimes_common import parse_signatures, parse_study


def _identical(x, y):
    if type(x) is not type(y):
        return False
    if type(x) is list:
        return len(x) == len(y) and all(_identical(a, b) for a, b in zip(x, y))
    if type(x) is dict:
        return x.keys() == y.keys() and all(_identical(x[k], y[k]) for k in x)
    return x == y


def _tail_vector(matrix, bits, raw):
    if type(raw) is not list or len(raw) != len(matrix):
        raise ValueError("Invalid tail dimensions")
    vals = [exact_result(x, probability=True) for x in raw]
    for group in _closed_communicating(matrix):
        target = min(bits[i] for i in group)
        if any(vals[i] != target for i in group):
            raise ValueError("Wrong boundary condition")
    if any(sum(x * p for x, p in zip(vals, row)) != vals[i] for i, row in enumerate(matrix)):
        raise ValueError("Tail probabilities fail harmonicity")
    return vals


def _edges(a, b, raw, bits, prior=None):
    left, right = _actual_matrix(a), _actual_matrix(b)
    unequal, support = set(), set()
    for i, row in enumerate(left):
        for j, p in enumerate(row):
            q = right[i][j]
            if p - q:
                unequal.add(i)
            if (p == 0) != (q == 0):
                support.add(i)
    result = {"different_rows": sorted(unequal), "different_support": sorted(support)}
    for side, mat in (("left", left), ("right", right)):
        field = side + "_tail"
        values = _tail_vector(mat, bits, raw[field])
        result[field] = raw[field]
        if prior is not None:
            result[side + "_effects"] = [str(abs(p - Fraction(prior[field][i])))
                                         for i, p in enumerate(values)]
    return result


def _signatures(subject, result):
    a, b, left, right, bits = parse_signatures(subject)
    base = _edges(a, b, result["baseline"], bits)
    ok = not base["different_rows"]
    compatible = True
    rows = []
    for j, key in enumerate(sorted(right)):
        x, y = left[key], right[key]
        diff = _edges(x.world, y.world, result["members"][j], bits, base)
        if diff["different_rows"]:
            ok = False
        if x.target != y.target:
            compatible = False
        rows.append(dict(diff, label=key, same_target=x.target == y.target))
    return {"baseline": base, "members": rows, "signature_match": ok,
            "intervention_compatible": ok and compatible}


def _certificate(study, model, receipt):
    # The independent occupation consumer checks closure, class completeness,
    # stationary balance and Dirichlet equations, including boundary values.
    check_occupation(model, receipt)
    groups = receipt["bottom_classes"]
    if any(type(i) is not int for g in groups for i in g):
        raise ValueError("Invalid class index")
    matrix = _actual_matrix(model)
    witnesses = {}
    for start in study.basin:
        seen = {start}
        todo = [start]
        while todo:
            for j, p in enumerate(matrix[todo.pop()]):
                if p > 0 and j not in seen:
                    seen.add(j)
                    todo.append(j)
        for k, g in enumerate(groups):
            if seen.intersection(g):
                witnesses.setdefault(k, start)
    reachable = sorted(witnesses)
    masses = []
    for k, g in enumerate(groups):
        nu = receipt["stationary_laws"][k]
        masses.append(1 - sum(Fraction(nu[j]) for j, i in enumerate(g) if not study.bits[i]))
    weights = [list(map(Fraction, row)) for row in receipt["absorption_weights"]]
    tails = [1 - sum(v for v, m in zip(row, masses) if m < 1) for row in weights]
    chain = {"occupation": receipt, "stationary_true_mass": list(map(str, masses)),
             "reachable_classes": reachable, "witness_starts": [witnesses[k] for k in reachable],
             "tail_probability": list(map(str, tails))}
    return chain, matrix, masses, weights, tails


def _path(start, matrix, groups):
    queue = [[start]]
    seen = {start}
    for path in queue:
        if any(path[-1] in g for g in groups):
            return path
        for j, p in enumerate(matrix[path[-1]]):
            if p and j not in seen:
                queue.append([*path, j])
                seen.add(j)
    raise ValueError("No entry path")


def _gates(study, chain, matrix, masses):
    groups = chain["occupation"]["bottom_classes"]
    reached = chain["reachable_classes"]
    observed = sorted(set(masses[j] for j in reached))
    n = len(matrix)
    outside = sorted(set(range(n)).difference(study.region))
    leaks = [[i, j] for i in study.region for j in outside if matrix[i][j] > 0]
    wrong = [groups[k] for k in reached if masses[k] - study.target]
    varied = any(study.bits[i] != study.bits[study.region[0]] for i in study.region)
    exact = not leaks and varied and observed == [study.target]

    # Send each Dirac mass forward and record the time-t probability of truth.
    histories, entry = [], []
    columns = list(zip(*matrix))
    for start in range(n):
        row = [int(i == start) for i in range(n)]
        path = [row[start] * study.bits[start]]
        for t in range(1, n + 2):
            row = [sum(x * p for x, p in zip(row, col)) for col in columns]
            path.append(1 - sum(x for x, bit in zip(row, study.bits) if not bit))
            if t == n:
                entry.append(sum(row[i] for group in groups for i in group))
        histories.append(path)
    spans, pairs = [], []
    contrasts = []
    for k, i in enumerate(study.basin):
        positive = histories[i][1:]
        spans.append(max(abs(x - y) for x in positive for y in positive))
        pairs.append(next(([a, b] for a, x in enumerate(positive, 1)
                           for b, y in enumerate(positive, 1) if y - x == spans[-1] and y > x), None))
        for t, mass in enumerate(histories[i]):
            if mass != study.bits[study.basin[0]]:
                contrasts.append((t, k, [i, t, str(mass)]))
    return {
        "region_varies": varied, "leaking_edges": leaks, "wrong_target_classes": wrong,
        "sharp_true_masses": list(map(str, observed)), "no_common_target": observed[0] != observed[-1],
        "exact_gr": exact, "descriptor_contrast": min(contrasts)[2] if contrasts else None,
        "confirmatory_gr": exact and bool(contrasts),
        "positive_time_spreads": list(map(str, spans)), "forward_rich": max(spans) > 0,
        "uniform_forward_rich": min(spans) > 0, "positive_time_pairs": pairs,
        "persistent_mass": str(min(observed[0], 1 - observed[-1])),
        "entry_paths": [_path(i, matrix, groups) for i in range(n)],
        "entry_horizon": n, "uniform_entry_lower_bound": str(min(entry)),
    }


def _decode(study):
    conflicts, decoder = [], []
    for label in sorted(set(study.observation)):
        indices = [i for i, x in enumerate(study.observation) if x == label]
        first = indices[0]
        decoder.append({"label": label, "in_region": first in study.region,
                        "truth": study.bits[first]})
        for i in indices:
            for j in indices:
                if i < j and ((i in study.region) != (j in study.region)
                              or study.bits[i] != study.bits[j]):
                    conflicts.append([i, j])
    return {"conflicts": sorted(conflicts), "decoder": decoder if not conflicts else None}


def _decisions(study, result):
    base, matrix, masses, _, tails = _certificate(study, study.base, result["baseline"]["occupation"])
    gates = _gates(study, base, matrix, masses)
    grounding = _decode(study)
    records, winners, gr_winners, scores = [], [], [], []
    starts = study.comparison
    for pos, member in enumerate(study.members):
        cert = result["protocols"][pos]["treated"]["occupation"]
        data, _, observed, weights, treated = _certificate(study, member.world, cert)
        row = {"label": member.label, "target": member.target, "treated": data}
        if gates["exact_gr"]:
            # Under GR, independently use absorption into opposing classes.
            opposing = [j for j, m in enumerate(observed)
                        if (m < 1 if study.target == 1 else m == 1)]
            row["opposing_classes"] = opposing
            effects = [sum(weights[i][j] for j in opposing) for i in starts]
        else:
            effects = [abs(treated[i] - tails[i]) for i in starts]
        low = min(effects)
        scores.append((member.label, low))
        zeros = [i for i, e in zip(starts, effects) if not e]
        pr = gates["exact_gr"] and not zeros
        confirm = gates["confirmatory_gr"] and not zeros
        grounded = confirm and grounding["decoder"] is not None
        if pr:
            winners.append(member.label)
        if grounded:
            gr_winners.append(member.label)
        row.update(effects=list(map(str, effects)), minimum_effect=str(low),
                   minimizers=[i for i, e in zip(starts, effects) if e == low], zero_starts=zeros,
                   uniform_relative_pr=pr, confirmatory_uniform_relative_pr=confirm,
                   grounded_confirmatory_uniform_relative_pr=grounded)
        if study.mixture:
            before = sum(x * tails[i] for i, x in zip(starts, study.mixture))
            after = sum(x * treated[i] for i, x in zip(starts, study.mixture))
            row["mixture_effect"] = str(abs(after - before))
        records.append(row)
    best = [k for k, e in scores if all(e >= v for _, v in scores)]
    return {"baseline": base, "gates": gates, "grounding": grounding, "protocols": records,
            "best_margin_labels": best, "uniform_witnesses": winners, "grounded_witnesses": gr_winners}


def verify(operation: str, subject: dict, result: dict) -> bool:
    try:
        if operation == "regime_signature":
            return _identical(result, _signatures(subject, result))
        expected = _decisions(parse_study(operation, subject), result)
        return _identical(result, expected)
    except (AppError, ValueError, TypeError, IndexError, KeyError):
        return False
