"""Exact one-step finite model-set and categorical sample checker.

A model has a transported prior for every comparison start, a hidden transition
for every intervention and state, and an after-transition observation kernel.
Rows in the fixed design identify a start and a controlled label. The effect
is expected terminal reward under intervention minus reference. One input
contains design, its externally timestamped freeze declaration, and data. A hash
binds the declaration to the complete design, including candidates and reward.
An external audit must establish the sampling and timing declarations.
"""
import argparse
import hashlib
import json
from datetime import datetime
from pathlib import Path

from ..strict_json import strict_read
from .coverage import MAX_SAMPLES, accepts_counts, probability, rational


def design_digest(design):
    contents = json.dumps(design, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(contents.encode("utf-8")).hexdigest()


def labels(values):
    if not isinstance(values, list) or not values or any(type(x) is not str or not x for x in values):
        raise ValueError("expected a nonempty label list")
    if len(set(values)) != len(values):
        raise ValueError("duplicate labels")
    return values


def exact_keys(obj, keys):
    if not isinstance(obj, dict) or set(obj) != set(keys):
        raise ValueError(f"expected exactly these keys: {sorted(keys)}")
    return obj


def row(obj, keys):
    obj = exact_keys(obj, keys)
    result = {k: probability(obj[k]) for k in keys}
    if sum(result.values()) != 1:
        raise ValueError("model row must sum to one")
    return result


def timestamp(value):
    value = datetime.fromisoformat(value)
    if value.tzinfo is None:
        raise ValueError("provide timezone-aware timestamps")
    return value


def model_tables(model, design):
    starts, actions = design["starts"], design["actions"]
    categories, states = design["categories"], labels(model["states"])
    exact_keys(model, ["states", "prior", "transition", "sensor", "reward"])
    prior = {s: row(v, states) for s, v in exact_keys(model["prior"], starts).items()}
    transitions = {}
    sensors = {}
    for key, storage, output in [("transition", transitions, states), ("sensor", sensors, categories)]:
        for a, bank in exact_keys(model[key], actions).items():
            storage[a] = {z: row(v, output) for z, v in exact_keys(bank, states).items()}
    rewards = {z: rational(v) for z, v in exact_keys(model["reward"], states).items()}
    return states, prior, transitions, sensors, rewards


def evaluate_model(model, design):
    starts, actions, categories = (design[k] for k in ("starts", "actions", "categories"))
    states, prior, transitions, sensors, rewards = model_tables(model, design)
    predicted = {(s, a): {y: sum(prior[s][z] * transitions[a][z][y] for z in states)
                           for y in states} for s in starts for a in actions}
    observed = {}
    for name in sorted(design["rows"]):
        spec = design["rows"][name]
        s, a = spec["start"], spec["action"]
        observed[name] = {o: sum(predicted[s, a][y] * sensors[a][y][o] for y in states)
                          for o in categories}
    baseline, intervention = design["reference"], design["intervention"]
    effects = {s: sum((predicted[s, intervention][y] - predicted[s, baseline][y]) * rewards[y]
                      for y in states) for s in starts}
    return observed, effects


def validate_subject(design, data, freeze):
    exact_keys(design, ["starts", "actions", "categories", "reference", "intervention", "rows", "models", "alpha"])
    starts, actions, categories = (labels(design[k]) for k in ("starts", "actions", "categories"))
    if design["reference"] not in actions or design["intervention"] not in actions:
        raise ValueError("unknown intervention label")
    if not isinstance(design["rows"], dict) or not design["rows"]:
        raise ValueError("no registered observation design")
    for spec in design["rows"].values():
        exact_keys(spec, ["start", "action", "n"])
        if spec["start"] not in starts or spec["action"] not in actions:
            raise ValueError("row label outside design")
        if type(spec["n"]) is not int or not 1 <= spec["n"] <= MAX_SAMPLES:
            raise ValueError("each design row requires a fixed positive sample size")
    models = design["models"]
    if not isinstance(models, dict) or not models:
        raise ValueError("no enumerated structural candidates")
    alpha = probability(design["alpha"])
    if not 0 < alpha < 1:
        raise ValueError("alpha must be strictly between zero and one")
    mode = data["kind"]
    if mode == "exact_law":
        exact_keys(data, ["kind", "rows"])
        supplied = {k: row(v, categories) for k, v in exact_keys(data["rows"], design["rows"]).items()}
        status = "exact_finite_law_fiber"
    elif mode == "categorical_counts":
        exact_keys(data, ["kind", "rows", "collection_started_at", "sampling_design"])
        if data["sampling_design"] != "fixed_size_independent_iid_categorical_rows":
            raise ValueError("unsupported sampling design")
        exact_keys(freeze, ["design_sha256", "frozen_at"])
        if freeze["design_sha256"] != design_digest(design):
            raise ValueError("freeze does not bind this design")
        prospective = timestamp(freeze["frozen_at"]) < timestamp(data["collection_started_at"])
        supplied = exact_keys(data["rows"], design["rows"])
        for k, v in supplied.items():
            exact_keys(v, categories)
            if any(type(count) is not int or count < 0 for count in v.values()):
                raise ValueError("invalid category count")
            if sum(v.values()) != design["rows"][k]["n"]:
                raise ValueError("sample size differs from registered design")
        status = "prospective_conditional_coverage" if prospective else "retrospective_descriptive_only"
    else:
        raise ValueError("unsupported evidence kind")
    return mode, supplied, status, alpha


def check(design, data, freeze=None):
    """Compare exact represented laws or intersect a frozen confidence set with all candidates."""
    mode, supplied, status, alpha = validate_subject(design, data, freeze)
    starts, models = design["starts"], design["models"]
    values, accepted, rejected = [], [], {}
    for model_id in sorted(models):
        model = models[model_id]
        observed, effects = evaluate_model(model, design)
        if mode == "exact_law":
            exclusions = [k for k in observed if observed[k] != supplied[k]]
        else:
            exclusions = accepts_counts(observed, supplied, alpha)
        if exclusions:
            rejected[model_id] = exclusions
            continue
        accepted.append(model_id)
        values.extend((model_id, s, effects[s]) for s in starts)
    result = {"evidence": status, "accepted_models": accepted, "excluded": rejected,
              "familywise_alpha": str(alpha) if status == "prospective_conditional_coverage" else None,
              "comparison_count": len(values), "bounds": None}
    if values:
        lo = min(v for _, _, v in values)
        hi = max(v for _, _, v in values)
        gap = min(abs(v) for _, _, v in values)
        result["bounds"] = {
            "signed_lower": str(lo), "signed_upper": str(hi), "min_absolute": str(gap),
            "signs": sorted({(v > 0) - (v < 0) for _, _, v in values}),
            "identified_by_start": {s: len({v for _, t, v in values if t == s}) == 1 for s in starts},
            "lower_witness": list(next((m,s) for m,s,v in values if v == lo)),
            "upper_witness": list(next((m,s) for m,s,v in values if v == hi)),
            "zero_witness": next(([m,s] for m,s,v in values if v == 0), None),
        }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    _, request = strict_read(parser.parse_args().input)
    print(json.dumps(check(request["design"], request["data"], request.get("freeze")), indent=2))


if __name__ == "__main__":
    main()
