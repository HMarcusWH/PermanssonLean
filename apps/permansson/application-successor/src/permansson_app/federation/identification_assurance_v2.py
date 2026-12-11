"""Finite represented-law fibers of the literal I16 structural model family.

Structural fibers use normalized probabilities, independently of count scale.
The explicit finite partition is not an implicit discharge of the foreign
primitive-quotient premises. Confidence acceptance, population compatibility,
directional sign and a uniform absolute gap remain distinct outputs.
"""
from fractions import Fraction
from hashlib import sha256

from ..composition_v2.identified_set import compute as family_compute
from ..identity import canonical_bytes
from .finite_law_v2 import compute as law_compute, REQUEST as LAW_REQUEST
from .typed_exchange_v2 import OBJECT, exact_object

REQUEST = "Permansson.App.IdentificationAssuranceRequest.v2"
RECEIPT = "Permansson.App.IdentificationAssuranceEvidence.v2"
LAW_UNIT = "probability_mass"
LAW_TIME = "after_controlled_transition"
MAX_BYTES = 1024 * 1024


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _hash(value):
    return sha256(canonical_bytes(value)).hexdigest()


def _wire(labels, values):
    return {"format": OBJECT, "kind": "probability", "labels": labels, "values": values,
            "unit": LAW_UNIT, "time": LAW_TIME}


def _represented(raw, labels):
    value = exact_object(raw)
    _require(value["kind"] in ("probability", "count_measure") and value["labels"] == labels
             and value["unit"] == LAW_UNIT and value["time"] == LAW_TIME,
             "population law requires the complete declared category carrier and chronology")
    answer = law_compute({"format": LAW_REQUEST, "operation": "describe", "source": value})["result"]
    _require(answer["probability"] is not None, "zero population mass has no represented observation law")
    return answer["probability"]


def _bounds(rows, starts):
    values = [(row["model_id"], start, Fraction(row["effects"][start])) for row in rows for start in starts]
    if not values:
        return {"status": "EMPTY", "count": 0, "signed_lower": None, "signed_upper": None,
                "uniform_absolute_gap": None, "signs": [], "direction": "NO_COMPATIBLE_MODEL",
                "minimum_witness": None}
    lower = min(v for _, _, v in values)
    upper = max(v for _, _, v in values)
    witness = min(values, key=lambda x: abs(x[2]))
    signs = sorted({(v > 0) - (v < 0) for _, _, v in values})
    return {"status": "NONEMPTY", "count": len(values), "signed_lower": str(lower),
            "signed_upper": str(upper), "uniform_absolute_gap": str(abs(witness[2])),
            "signs": signs, "direction": "STRICTLY_POSITIVE" if signs == [1] else
            "STRICTLY_NEGATIVE" if signs == [-1] else "ZERO_ONLY" if signs == [0] else "NO_UNIFORM_DIRECTION",
            "minimum_witness": {"model_id": witness[0], "start": witness[1], "signed_effect": str(witness[2])}}


def compute(request, expected=None):
    """Check every original model/start, represented-law fiber and optional coarsening.

    ``population_laws`` is required only for an exact-law subject. Its count
    rows are representations of an asserted population law, never samples.
    Categorical sample evidence uses the original I16 sampling region and
    retains its actual-law, model-membership and freeze premises.
    """
    _require(type(request) is dict and set(request) ==
             {"format", "subject", "population_laws", "coarsening", "quotient"}
             and request["format"] == REQUEST, "unregistered identification assurance request")
    _require(len(canonical_bytes(request)) <= MAX_BYTES, "finite identification input allowance exceeded")
    family = family_compute(request["subject"])
    design, data = request["subject"]["design"], request["subject"]["data"]
    labels, starts = design["categories"], design["starts"]
    row_ids = sorted(design["rows"])
    table = family["table"]
    # All rows are actual prior-transition-sensor calculations in I16. They
    # enter the same normalized complete law representation as external counts.
    laws = {row["model_id"]: {r: _represented(_wire(labels, [row["observed"][r][c] for c in labels]), labels)
            for r in row_ids} for row in table}
    groups = {}
    for row in table:
        identifier = row["model_id"]
        key = canonical_bytes(laws[identifier])
        groups.setdefault(key, []).append(identifier)
    classes = list(groups.values())
    quotient = request["quotient"]
    _require(type(quotient) is dict and set(quotient) == {"kind", "classes"}
             and quotient["kind"] == "finite_explicit_partition",
             "primitive quotient soundness/exactness requires external typed premises; select the checked finite partition")
    _require(type(quotient["classes"]) is list and canonical_bytes(quotient["classes"]) == canonical_bytes(classes),
             "explicit quotient must contain every model exactly once and exactly the represented-law fibers")
    by_id = {row["model_id"]: row for row in table}
    fibers = []
    for members in classes:
        witness = None
        for start in starts:
            for left in members:
                for right in members:
                    if Fraction(by_id[left]["effects"][start]) != Fraction(by_id[right]["effects"][start]):
                        witness = {"left": left, "right": right, "start": start,
                                   "left_effect": by_id[left]["effects"][start],
                                   "right_effect": by_id[right]["effects"][start]}
                        break
                if witness:
                    break
            if witness:
                break
        fibers.append({"models": members, "represented_law_sha256": _hash(laws[members[0]]),
                       "represented_laws": laws[members[0]],
                       "effect_constant_by_start": {s: len({Fraction(by_id[m]["effects"][s]) for m in members}) == 1
                                                    for s in starts},
                       "nonidentification_witness": witness})
    target = None
    population_members = None
    if data["kind"] == "exact_law":
        _require(type(request["population_laws"]) is dict and set(request["population_laws"]) == set(row_ids),
                 "exact population evidence must cover every declared observation row")
        target = {r: _represented(request["population_laws"][r], labels) for r in row_ids}
        _require(all(target[r] == [str(Fraction(data["rows"][r][c])) for c in labels] for r in row_ids),
                 "typed population law differs from the original literal identified-set subject")
        population_members = [row["model_id"] for row in table if laws[row["model_id"]] == target]
        _require(population_members == family["numeric"]["accepted_models"], "population fiber/domain correspondence failed")
    else:
        _require(request["population_laws"] is None, "finite counts are not an observed population law or posterior")
    coarse = None
    if request["coarsening"] is not None:
        spec = request["coarsening"]
        _require(target is not None, "post-sample coarsening cannot reuse a prespecified confidence acceptance region")
        _require(type(spec) is dict and set(spec) == {"target", "mapping"}, "coarsening requires a complete typed map")
        def push(law):
            return {r: law_compute({"format": LAW_REQUEST, "operation": "pushforward",
                                   "source": _wire(labels, law[r]), **spec})["result"]["probability"] for r in row_ids}
        coarse_target = push(target)
        coarse_laws = {m: push(law) for m, law in laws.items()}
        coarse_members = [m for m in family["model_ids"] if coarse_laws[m] == coarse_target]
        _require(set(population_members) <= set(coarse_members), "common coarsening lost a compatible original model")
        coarse = {"target_labels": spec["target"], "mapping": spec["mapping"],
                  "population_laws": coarse_target, "compatible_models": coarse_members,
                  "inclusion": "ORIGINAL_POPULATION_FIBER_SUBSET_OF_COARSENED_POPULATION_FIBER",
                  "bounds": _bounds([by_id[m] for m in coarse_members], starts),
                  "scope": "SAME_DECLARED_MODEL_FAMILY_AND_COMMON_DETERMINISTIC_MAP"}
    accepted = family["numeric"]["accepted_models"]
    result = {"format": RECEIPT, "request_sha256": _hash(request),
              "literal_family_evidence": family,
              "complete_domain": {"model_ids": family["model_ids"], "starts": starts,
                                  "observation_rows": row_ids, "categories": labels},
              "represented_law_fibers": fibers,
              "finite_partition": {"classes": classes, "status": "COMPLETE_EXACT_FINITE_PARTITION",
                                   "primitive_quotient_soundness": "NOT_DISCHARGED",
                                   "orbit_soundness": "NOT_DISCHARGED", "orbit_exactness": "NOT_DISCHARGED"},
              "population_target": target, "population_compatible_models": population_members,
              "sample_accepted_models": accepted if data["kind"] == "categorical_counts" else None,
              "accepted_bounds": _bounds([by_id[m] for m in accepted], starts),
              "coarsening": coarse,
              "evidence_scope": {"population": "EXACT_ASSERTED_REPRESENTED_LAW" if target is not None else "NOT_OBSERVED",
                  "sampling_region": family["numeric"]["evidence"], "coverage": family["coverage"],
                  "posterior": "NOT_A_POSTERIOR", "model_exhaustiveness": "DECLARED_FAMILY_ONLY",
                  "finite_data_does_not_establish_exhaustiveness": True,
                  "signed_integer_interval_provider_scope": "SOURCE_REFERENCE_ONLY_NO_REAL_MINIMAX_PROMOTION",
                  "external_premises": ["actual_registered_sampling_law", "true_model_membership",
                                        "authenticated_prespecification"] if target is None else []},
              "authority": {"provider_theorem_replayed": False, "receiving_lean_executed": False,
                            "empirical_identification": False, "scientific_exhaustiveness": False,
                            "production_qualified": False}}
    if expected is not None:
        _require(type(expected) is dict and canonical_bytes(result) == canonical_bytes(expected),
                 "identification evidence differs in model domain, represented law, type or authority")
    return result


def partition(subject):
    """Produce explicit finite classes; compute() independently rechecks them."""
    family = family_compute(subject)
    classes = {}
    for row in family["table"]:
        law = {r: {c: str(Fraction(v)) for c, v in values.items()} for r, values in row["observed"].items()}
        classes.setdefault(canonical_bytes(law), []).append(row["model_id"])
    return {"kind": "finite_explicit_partition", "classes": list(classes.values())}


def verify(request, evidence):
    # A verification call always needs an actual supplied receipt.
    if type(evidence) is not dict:
        return False
    try:
        compute(request, evidence)
        return True
    except (ValueError, KeyError, TypeError, ArithmeticError, RecursionError):
        return False
