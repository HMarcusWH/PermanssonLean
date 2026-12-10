"""Literal finite model-family evidence; no claim of empirical exhaustiveness."""
from fractions import Fraction
from hashlib import sha256

from ..identity import canonical_bytes
from ..identification.checker import check, evaluate_model, model_tables
from ..identification.replay import verify

FORMAT = "Permansson.App.IdentifiedSetEvidence.v2"
MAX_BYTES = 512 * 1024
MAX_MODELS = 8
MAX_STATES = 8
MAX_STARTS = 8
MAX_ACTIONS = 8
MAX_CATEGORIES = 8
MAX_ROWS = 16


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def compute(subject, expected=None):
    _require(type(subject) is dict and set(subject) == {"design", "data", "freeze"},
             "identified-set evidence needs the exact complete original subject")
    _require(len(canonical_bytes(subject)) <= MAX_BYTES, "finite model-family byte bound exceeded")
    design, data, freeze = (subject[k] for k in ("design", "data", "freeze"))
    _require(type(design) is dict, "finite design required")
    for key, maximum in (("models", MAX_MODELS), ("starts", MAX_STARTS), ("actions", MAX_ACTIONS),
                         ("categories", MAX_CATEGORIES), ("rows", MAX_ROWS)):
        _require(key in design and type(design[key]) in (dict, list) and 1 <= len(design[key]) <= maximum,
                 "identified-set selected finite dimension exceeded: " + key)
    for model in design["models"].values():
        _require(type(model) is dict and type(model.get("states")) is list
                 and 1 <= len(model["states"]) <= MAX_STATES, "hidden-state dimension exceeded")
    numeric = check(design, data, freeze)
    _require(verify(subject, numeric), "independent finite family replay failed")
    model_ids = sorted(design["models"])
    table = []
    for identifier in model_ids:
        observed, effects = evaluate_model(design["models"][identifier], design)
        # A separate hidden-edge enumeration checks the extra literal table.
        states, prior, moves, sensors, reward = model_tables(design["models"][identifier], design)
        for row_id, row in design["rows"].items():
            s, a = row["start"], row["action"]
            for category in design["categories"]:
                replayed = sum((prior[s][z] * moves[a][z][y] * sensors[a][y][category]
                                for z in states for y in states), Fraction())
                _require(replayed == observed[row_id][category], "literal observation law differs")
        for start in design["starts"]:
            replayed = sum((prior[start][z] * reward[y] *
                            (moves[design["intervention"]][z][y] - moves[design["reference"]][z][y])
                            for z in states for y in states), Fraction())
            _require(replayed == effects[start], "literal transported effect differs")
        table.append({"model_id": identifier,
                      "observed": {r: {c: str(v) for c, v in vals.items()} for r, vals in observed.items()},
                      "effects": {s: str(effects[s]) for s in design["starts"]},
                      "accepted": identifier in numeric["accepted_models"]})
    candidates = [(row["model_id"], s, Fraction(row["effects"][s]))
                  for row in table if row["accepted"] for s in design["starts"]]
    witness = None
    if candidates:
        m, s, q = min(candidates, key=lambda x: abs(x[2]))
        witness = {"model_id": m, "start": s, "signed_effect": str(q), "absolute_effect": str(abs(q))}
    evidence = {"format": FORMAT, "subject_sha256": sha256(canonical_bytes(subject)).hexdigest(),
                "model_ids": model_ids, "starts": design["starts"],
                "chronology": "prior_action_transition_observation", "table": table,
                "numeric": numeric, "absolute_minimum_witness": witness,
                "domain": "DECLARED_ENUMERATED_FAMILY_CROSS_ALL_TRANSPORTED_STARTS",
                "coverage": {
                    "claim": "CONDITIONAL_ON_ACTUAL_REGISTERED_COUNT_LAWS" if
                    numeric["evidence"] == "prospective_conditional_coverage" else "NOT_CLAIMED",
                    "actual_sampling_law": "NOT_ESTABLISHED",
                    "freeze_authentication": "NOT_ESTABLISHED",
                    "posterior": "NOT_A_POSTERIOR",
                },
                "authority": {"scientific_exhaustiveness": False, "empirical_identification": False,
                              "receiving_lean_executed": False, "production_qualified": False}}
    if expected is not None:
        _require(type(expected) is dict and canonical_bytes(evidence) == canonical_bytes(expected),
                 "identified-set evidence differs from the exact complete subject")
    return evidence


def verify_evidence(subject, evidence):
    # A verification call always needs an actual supplied receipt.
    if type(evidence) is not dict:
        return False
    try:
        compute(subject, evidence)
        return True
    except (ValueError, KeyError, TypeError, ArithmeticError, RecursionError):
        return False
