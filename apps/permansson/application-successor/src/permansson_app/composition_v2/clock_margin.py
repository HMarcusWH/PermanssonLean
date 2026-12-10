"""Full finite comparison-domain R7 intervals bound to actual typed primitives.

Every quantity is recomputed by the existing independent interval receiver.
Both model error legs come from actual observable enclosures. The sharper
analytic TV error expression remains a separate conditional capability.
"""
from fractions import Fraction
from itertools import product

from ..ct_contract import PROFILE, decision, parse as parse_interval, probability_row, rational
from ..engines.ct_interval import produce
from ..engines.cq1 import _states
from ..finite_world import compare_strategic_intervention, induced_kernel, parse_finite_world
from ..identity import canonical_bytes, semantic_identity
from ..receipts.ct_interval import verify as check_interval

REQUEST = "Permansson.App.FullDomainClockMarginRequest.v2"
RECEIPT = "Permansson.App.FullDomainClockMarginEvidence.v2"
ROLES = ("reference", "intervention", "approximate", "approximate_intervention")


def absolute_interval(lower, upper):
    if lower > upper:
        raise ValueError("reversed interval")
    lo = -upper if upper < 0 else lower if lower > 0 else Fraction(0)
    return lo, max(abs(lower), abs(upper))


def difference(first, second):
    return first[0] - second[1], first[1] - second[0]


def parse(raw):
    fields = {"format", *ROLES, "target", "comparison", "initial_laws", "property",
              "clock_rate", "time", "order", "threshold"}
    if type(raw) is not dict or set(raw) != fields or raw["format"] != REQUEST:
        raise ValueError("invalid full-domain clock-margin subject")
    if raw["target"] != "alpha":
        raise ValueError("this typed receiving version supports action-selection interventions")
    worlds = tuple(parse_finite_world(raw[key]) for key in ROLES)
    compare_strategic_intervention(worlds[0], worlds[1], "alpha")
    compare_strategic_intervention(worlds[2], worlds[3], "alpha")
    base, approx = worlds[0], worlds[2]
    if (base.strategic, base.world, base.actions, base.feasible) != (
            approx.strategic, approx.world, approx.actions, approx.feasible):
        raise ValueError("all four models require identical typed labeled domains and feasibility")
    if any(set(row) != set(base.actions) for row in base.feasible.values()):
        raise ValueError("literal clock receiving profile requires all declared moves feasible")
    states = tuple(product(base.strategic, base.world))
    if not 2 <= len(states) <= 8:
        raise ValueError("full comparison profile supports two to eight joint states")
    starts = _states(raw["comparison"], states, "comparison", minimum=2)
    prop = raw["property"]
    if type(prop) is not dict or prop.get("kind") not in ("endpoint", "signed_endpoint", "killed"):
        raise ValueError("unknown endpoint, signed endpoint or killed-path property")
    kind = prop["kind"]
    fields = {"kind", "region"} if kind == "killed" else {"kind", "score"}
    if kind == "signed_endpoint":
        fields.add("score_bound")
    if set(prop) != fields:
        raise ValueError("property kind and exact fields differ")
    # The original interval contract owns rational, denominator, clock, score,
    # dimension and strict-tail validation, including time zero.
    requests = []
    for world in worlds:
        kernel = [[str(v) for v in row] for row in induced_kernel(world)]
        per_start = []
        for i in range(len(states)):
            request = {"profile": PROFILE, "quantity": kind, "kernel": kernel,
                       "initial": [str(int(i == j)) for j in range(len(states))],
                       **{k: raw[k] for k in ("clock_rate", "time", "order", "threshold")},
                       **{k: v for k, v in prop.items() if k != "kind"}}
            parse_interval(request)
            per_start.append(request)
        requests.append(per_start)
    laws = raw["initial_laws"]
    if type(laws) is not list or len(laws) > 8:
        raise ValueError("up to eight named rational initial laws are supported")
    initials, names = [], set()
    for entry in laws:
        if type(entry) is not dict or set(entry) != {"name", "weights"}:
            raise ValueError("initial law requires name and complete weight vector")
        name = entry["name"]
        if type(name) is not str or not 1 <= len(name) <= 64 or not name.isascii() or not name.isalnum() or name in names:
            raise ValueError("invalid or duplicate initial law name")
        names.add(name)
        initials.append((name, probability_row(entry["weights"], len(states))))
    domain = [{"kind": "point", "state": list(y),
               "weights": [str(int(z == y)) for z in states]} for y in starts]
    domain += [{"kind": "mixture", "name": name, "weights": list(map(str, weights))}
               for name, weights in initials]
    return worlds, states, starts, tuple(initials), requests, domain


def _wire(interval):
    return list(map(str, interval))


def compute(raw, expected=None):
    worlds, states, starts, initials, requests, domain = parse(raw)
    checked = []
    for role, per_start in zip(ROLES, requests):
        records = []
        for y, request in zip(states, per_start):
            value = produce(request)
            if not check_interval(request, value):
                raise ValueError("independent exact clock interval replay rejected a point bound")
            records.append({"state": list(y), "request": request, "evidence": value})
        checked.append({"role": role, "points": records})
    values = [[tuple(map(Fraction, point["evidence"]["interval"])) for point in role["points"]]
              for role in checked]
    rows = []
    for start in domain:
        weights = tuple(map(Fraction, start["weights"]))
        intervals = [tuple(sum((p * v[j] for p, v in zip(weights, leg)), Fraction(0)) for j in (0, 1))
                     for leg in values]
        ref_signed = difference(intervals[0], intervals[1])
        app_signed = difference(intervals[2], intervals[3])
        ref_abs, app_abs = absolute_interval(*ref_signed), absolute_interval(*app_signed)
        base_error = absolute_interval(*difference(intervals[0], intervals[2]))
        treated_error = absolute_interval(*difference(intervals[1], intervals[3]))
        rows.append({"start": start, "values": dict(zip(ROLES, map(_wire, intervals))),
                     "reference_signed_effect": _wire(ref_signed), "approximate_signed_effect": _wire(app_signed),
                     "reference_absolute_effect": _wire(ref_abs), "approximate_absolute_effect": _wire(app_abs),
                     "baseline_error": _wire(base_error), "intervention_error": _wire(treated_error)})
    def minimum(key):
        return tuple(min(Fraction(row[key][i]) for row in rows) for i in (0, 1))
    reference_margin = minimum("reference_absolute_effect")
    approximate_margin = minimum("approximate_absolute_effect")
    errors = [max(Fraction(row[key][1]) for row in rows) for key in ("baseline_error", "intervention_error")]
    lower = reference_margin[0] - sum(errors)
    witness = min(range(len(rows)), key=lambda i: Fraction(rows[i]["approximate_absolute_effect"][1]))
    generators = []
    rate = Fraction(raw["clock_rate"])
    for role, world in zip(ROLES, worlds):
        kernel = induced_kernel(world)
        generators.append({"role": role, "Q": [[str(rate * (v - int(i == j))) for j, v in enumerate(row)]
                                               for i, row in enumerate(kernel)]})
    result = {"format": RECEIPT, "subject": semantic_identity("R7-FULL-DOMAIN-v2", raw),
              "scope": "ACTUAL_TYPED_SAME_CLOCK_COMPLETE_FINITE_DOMAIN", "quantity": raw["property"]["kind"],
              "initial_law_scope": "EXPLICIT_FINITE_MIXTURES_OF_ACTUAL_POINT_STARTED_CLOCK_LAWS",
              "comparison_count": len(rows), "point_state_count": len(states), "generators": generators,
              "points": checked, "domain": rows, "reference_margin_interval": _wire(reference_margin),
              "approximate_margin_interval": _wire(approximate_margin), "minimum_upper_witness": witness,
              "actual_observable_error_upper": {"baseline": str(errors[0]), "intervention": str(errors[1])},
              "transport_lower": str(lower),
              "strict_threshold_decision": decision(*approximate_margin, rational(raw["threshold"])),
              "verification": {"exact_receipt": "PASSED", "native_lean": "NOT_EXECUTED",
                               "error_source": "ACTUAL_MODEL_OBSERVABLE_ENCLOSURES",
                               "analytic_tv_expression_authority": "NOT_USED", "production_authority": False}}
    if expected is not None and canonical_bytes(expected) != canonical_bytes(result):
        raise ValueError("full-domain clock receipt differs from independent receiving recomputation")
    return result


def verify(raw, evidence):
    # A verification call always needs an actual supplied receipt.
    if type(evidence) is not dict:
        return False
    try:
        compute(raw, evidence)
        return True
    except (ValueError, KeyError, TypeError, ArithmeticError):
        return False
