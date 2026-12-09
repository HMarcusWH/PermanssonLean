"""Receipt replay by enumeration of hidden edges and a separate count-mass recurrence."""
import json
from fractions import Fraction

from .checker import model_tables, validate_subject


def _count_mass(n, k, p):
    if p == 1:
        return Fraction(k == n)
    if p == 0:
        return Fraction(k == 0)
    # Start at the nearer endpoint and move along consecutive binomial coefficients.
    if k > n - k:
        return _count_mass(n, n - k, 1 - p)
    prob = (1 - p) ** n
    for j in range(k):
        prob *= Fraction(n - j, j + 1) * p / (1 - p)
    return prob


def _replay(subject):
    if set(subject) not in ({"design", "data"}, {"design", "data", "freeze"}):
        raise ValueError("invalid identification subject")
    design, data = subject["design"], subject["data"]
    mode, supplied, status, alpha = validate_subject(design, data, subject.get("freeze"))
    per_start = {s: set() for s in design["starts"]}
    accepted, rejected, outcomes = [], {}, []
    comparisons = len(design["rows"]) * len(design["categories"])
    for model_id in sorted(design["models"]):
        states, prior, moves, sensor, rewards = model_tables(design["models"][model_id], design)
        failed = []
        for r in sorted(design["rows"]):
            spec = design["rows"][r]
            a, s, n = spec["action"], spec["start"], spec["n"]
            for o in design["categories"]:
                p = sum(prior[s][z] * moves[a][z][y] * sensor[a][y][o]
                        for z in states for y in states)
                if mode == "exact_law":
                    if supplied[r][o] != p:
                        failed.append(r)
                        break
                elif _count_mass(n, supplied[r][o], p) * comparisons * (n + 1) <= alpha:
                    failed.append([r, o])
        if failed:
            rejected[model_id] = failed
            continue
        accepted.append(model_id)
        for s in design["starts"]:
            delta = sum(prior[s][z] * rewards[y] * (moves[design["intervention"]][z][y]
                        - moves[design["reference"]][z][y]) for z in states for y in states)
            per_start[s].add(delta)
            outcomes.append((delta, [model_id, s]))
    bounds = None
    if outcomes:
        smallest = min(outcomes, key=lambda x: x[0])
        largest = max(outcomes, key=lambda x: x[0])
        bounds = {"signed_lower": str(smallest[0]), "signed_upper": str(largest[0]),
                  "min_absolute": str(min(abs(x) for x, _ in outcomes)),
                  "lower_witness": smallest[1], "upper_witness": largest[1],
                  "zero_witness": next((place for x, place in outcomes if x == 0), None),
                  "identified_by_start": {s: len(vals) == 1 for s, vals in per_start.items()},
                  "signs": sorted({(x > 0) - (x < 0) for x, _ in outcomes})}
    return {"accepted_models": accepted, "excluded": rejected, "evidence": status,
            "familywise_alpha": str(alpha) if status == "prospective_conditional_coverage" else None,
            "comparison_count": len(outcomes), "bounds": bounds}


def verify(subject, receipt):
    """Check all JSON fields and types, including emptiness and evidence scope."""
    try:
        # Distinguish boolean and numeric fields even where Python compares True == 1.
        return json.dumps(_replay(subject), sort_keys=True, allow_nan=False) == json.dumps(
            receipt, sort_keys=True, allow_nan=False)
    except (TypeError, ValueError, KeyError, ArithmeticError, OverflowError):
        return False
