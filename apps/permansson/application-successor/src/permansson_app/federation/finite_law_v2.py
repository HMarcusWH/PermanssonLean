"""Finite law correspondence using the unchanged original exact-law core.

Count data, raw/subprobability mass and represented probability are distinct.
Normalization is explicit and requires positive mass. Every operation binds a
complete ordered carrier, unit and time convention. The independent replay
uses scalar sums rather than the producer core's channel/map methods. There
is no general posterior, continuous law, or independence inference here.
"""
from fractions import Fraction
from hashlib import sha256

from ..identity import canonical_bytes
from ._finite_law_core_v1 import CountMeasure, Probability, RawMass
from .typed_exchange_v2 import exact_object, rational

REQUEST = "Permansson.App.FiniteLawRequest.v2"
RECEIPT = "Permansson.App.FiniteLawReceipt.v2"
OPERATIONS = {
    "describe": set(), "normalize": set(), "event": {"event"},
    "condition": {"event"}, "pushforward": {"target", "mapping"},
    "channel": {"target", "rows"}, "tv": {"other"}, "same_law": {"other"},
    "as_counts": set(), "kill": {"event"},
}
MAX_BYTES = 512 * 1024


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _carrier(obj):
    value = exact_object(obj)
    kind, domain = value["kind"], tuple(value.get("labels", ()))
    _require(kind in ("count_measure", "raw_mass", "subprobability", "probability"),
             "finite law requires a nonnegative exact mass object")
    if kind == "count_measure":
        core = CountMeasure(domain, tuple((a, int(n)) for a, n in value["atoms"]))
        mass = core.raw()
    else:
        mass = RawMass(domain, tuple(rational(n) for n in value["values"]))
        core = Probability(domain, mass.values) if kind == "probability" else mass
    return value, core, mass


def _probability(value, core, mass):
    _require(value["kind"] in ("count_measure", "probability"),
             "raw and killed mass cannot be silently normalized into a probability")
    result = core if type(core) is Probability else mass.normalized()
    _require(result is not None, "zero mass has no represented probability")
    return result


def _event(value, domain):
    _require(type(value) is list and all(type(x) is str for x in value)
             and len(set(value)) == len(value) and set(value) <= set(domain),
             "event must be a set of declared labels without duplicates")
    return value


def _same_convention(a, b):
    _require(a["time"] == b["time"] and a["unit"] == b["unit"],
             "unit or time convention differs")


def _parse(request):
    _require(type(request) is dict and type(request.get("operation")) is str,
             "expected a finite-law operation")
    operation = request["operation"]
    _require(operation in OPERATIONS and
             set(request) == {"format", "operation", "source"} | OPERATIONS[operation]
             and request["format"] == REQUEST, "unregistered finite-law request shape")
    _require(len(canonical_bytes(request)) <= MAX_BYTES, "finite-law request exceeds byte allowance")
    source, core, mass = _carrier(request["source"])
    if "event" in request:
        _event(request["event"], core.domain)
    other = None
    if "other" in request:
        other = _carrier(request["other"])
        _same_convention(source, other[0])
        _require(core.domain == other[1].domain, "complete ordered domains differ")
    rows = None
    if operation in ("channel", "pushforward"):
        target = request["target"]
        _require(type(target) is list and 0 < len(target) <= 24 and
                 all(type(x) is str and 0 < len(x) <= 256 for x in target)
                 and len(set(target)) == len(target), "invalid complete target labels")
        if operation == "channel":
            _require(type(request["rows"]) is dict and set(request["rows"]) == set(core.domain),
                     "channel requires every source row, including null source atoms")
            rows = {}
            for label, obj in request["rows"].items():
                value, channel, raw = _carrier(obj)
                _require(value["kind"] == "count_measure" and list(channel.domain) == target,
                         "channel requires exact labeled count rows")
                _same_convention(source, value)
                _require(raw.total > 0, "every channel row needs a positive normalizer")
                rows[label] = channel
        else:
            mapping = request["mapping"]
            _require(type(mapping) is dict and set(mapping) == set(core.domain) and
                     all(type(v) is str and v in target for v in mapping.values()),
                     "pushforward must map every source label into the exact target")
    return source, core, mass, other, rows


def _summary(source, mass):
    # A represented law is only descriptive for count data. Raw/subprobability
    # and killed mass carry their original total without an implicit division.
    law = mass.normalized() if source["kind"] in ("count_measure", "probability") else None
    return {"labels": list(mass.domain), "raw_mass": [str(x) for x in mass.values],
            "total": str(mass.total),
            "probability": None if law is None else [str(x) for x in law.values],
            "normalization": ("UNDEFINED_ZERO_TOTAL" if mass.total == 0 else
                              "REPRESENTED_PROBABILITY" if law is not None else "NOT_REQUESTED")}


def _produce(request, parsed):
    source, core, mass, other, rows = parsed
    operation = request["operation"]
    if operation == "describe":
        return _summary(source, mass)
    if operation == "kill":
        _require(mass.total <= 1 and source["kind"] in ("probability", "subprobability"),
                 "killing requires an actual probability or subprobability")
        values = [p if label in request["event"] else Fraction() for label, p in zip(core.domain, mass.values)]
        return {"kind": "subprobability", "labels": list(core.domain),
                "values": list(map(str, values)), "total": str(sum(values)), "normalized": False}
    if operation == "normalize":
        law = mass.normalized()
        _require(law is not None, "normalization requires positive mass")
        return {"labels": list(core.domain), "probability": list(map(str, law.values)),
                "original_total": str(mass.total), "operation": "EXPLICIT_NORMALIZATION"}
    law = _probability(source, core, mass)
    if operation == "event":
        return {"probability": str(law.event(request["event"]))}
    if operation == "condition":
        conditioned = law.condition(request["event"])
        return {"event_mass": str(law.event(request["event"])),
                "probability": None if conditioned is None else list(map(str, conditioned.values)),
                "posterior_status": "UNDEFINED_NULL_ATOM" if conditioned is None else "FINITE_POSITIVE_EVENT_ONLY"}
    if operation == "pushforward":
        pushed = law.pushforward(request["target"], request["mapping"])
        return {"labels": list(pushed.domain), "probability": list(map(str, pushed.values))}
    if operation == "channel":
        pushed = law.through(tuple(request["target"]), rows)
        return {"labels": list(pushed.domain), "probability": list(map(str, pushed.values)),
                "composition": "DECLARED_CONDITIONAL_ROWS"}
    if operation in ("tv", "same_law"):
        value, second, raw = other
        q = _probability(value, second, raw)
        if operation == "tv":
            return {"event_total_variation": str(law.tv(q)), "convention": "HALF_L1_ON_COMPLETE_DOMAIN"}
        return {"same_probability_law": law == q,
                "same_input_data": canonical_bytes(source) == canonical_bytes(value)}
    counts = law.as_counts()
    return {"labels": list(counts.domain), "atoms": [[a, str(n)] for a, n in counts.atoms],
            "inverse_scope": "PROBABILITY_EQUIVALENCE_ONLY"}


def _independent(request, parsed, result):
    """Reconstruct numerical claims from literal rows, without core operations."""
    source, core, mass, other, rows = parsed
    labels = source["labels"]
    def values(obj):
        return ([sum((Fraction(n) for b, n in obj["atoms"] if b == a), Fraction()) for a in obj["labels"]]
                if obj["kind"] == "count_measure" else [Fraction(p) for p in obj["values"]])
    raw = values(source)
    total = sum(raw, Fraction())
    op = request["operation"]
    p = [x / total for x in raw] if total else None
    if op == "describe":
        probability = p if source["kind"] in ("count_measure", "probability") else None
        expected = {"labels": labels, "raw_mass": list(map(str, raw)), "total": str(total),
                    "probability": None if probability is None else list(map(str, probability)),
                    "normalization": "UNDEFINED_ZERO_TOTAL" if total == 0 else
                    "REPRESENTED_PROBABILITY" if probability is not None else "NOT_REQUESTED"}
    elif op == "normalize":
        expected = {"labels": labels, "probability": list(map(str, p)), "original_total": str(total),
                    "operation": "EXPLICIT_NORMALIZATION"}
    elif op == "kill":
        v = [x if a in request["event"] else Fraction() for a, x in zip(labels, raw)]
        expected = {"kind": "subprobability", "labels": labels, "values": list(map(str, v)),
                    "total": str(sum(v)), "normalized": False}
    elif op in ("event", "condition"):
        q = sum((x for a, x in zip(labels, p) if a in request["event"]), Fraction())
        expected = ({"probability": str(q)} if op == "event" else
                    {"event_mass": str(q), "probability": None if not q else
                     [str(x / q if a in request["event"] else Fraction()) for a, x in zip(labels, p)],
                     "posterior_status": "UNDEFINED_NULL_ATOM" if not q else "FINITE_POSITIVE_EVENT_ONLY"})
    elif op in ("pushforward", "channel"):
        target = request["target"]
        v = []
        for b in target:
            if op == "pushforward":
                v.append(sum((x for a, x in zip(labels, p) if request["mapping"][a] == b), Fraction()))
            else:
                acc = Fraction()
                for a, x in zip(labels, p):
                    cells = request["rows"][a]["atoms"]
                    acc += x * sum(int(n) for label, n in cells if label == b) / sum(int(n) for _, n in cells)
                v.append(acc)
        expected = {"labels": target, "probability": list(map(str, v))}
        if op == "channel":
            expected["composition"] = "DECLARED_CONDITIONAL_ROWS"
    elif op in ("tv", "same_law"):
        other_raw = values(request["other"])
        q = [x / sum(other_raw) for x in other_raw]
        expected = ({"event_total_variation": str(sum(abs(a - b) for a, b in zip(p, q)) / 2),
                     "convention": "HALF_L1_ON_COMPLETE_DOMAIN"} if op == "tv" else
                    {"same_probability_law": p == q, "same_input_data":
                     canonical_bytes(source) == canonical_bytes(request["other"])})
    else:
        # Check the emitted inverse by exact ratios, not raw-list equality.
        _require(type(result) is dict and set(result) == {"labels", "atoms", "inverse_scope"}
                 and result["labels"] == labels and result["inverse_scope"] == "PROBABILITY_EQUIVALENCE_ONLY",
                 "count inverse scope or domain differs")
        _require(type(result["atoms"]) is list and len(result["atoms"]) == len(labels), "inverse rows differ")
        c = [rational(row[1]) for row in result["atoms"]]
        _require([row[0] for row in result["atoms"]] == labels and
                 all(x.denominator == 1 and x >= 0 for x in c) and sum(c) > 0,
                 "inverse must be a positive finite natural count measure")
        _require([x / sum(c) for x in c] == p, "inverse changes represented probability")
        return
    _require(canonical_bytes(result) == canonical_bytes(expected), "independent finite-law check failed")


def compute(request, prior=None):
    parsed = _parse(request)
    result = _produce(request, parsed)
    _independent(request, parsed, result)
    receipt = {"format": RECEIPT, "operation": request["operation"],
               "subject_sha256": sha256(canonical_bytes(request)).hexdigest(),
               "source_unit": parsed[0]["unit"], "source_time": parsed[0]["time"],
               "result": result, "scope": "DECLARED_COMPLETE_FINITE_CARRIER",
               "authority": {"provider_replayed": False, "receiving_lean_executed": False,
                             "independent_acceptance": False, "production_qualified": False}}
    if prior is not None:
        _require(type(prior) is dict and canonical_bytes(prior) == canonical_bytes(receipt),
                 "finite-law prior belongs to another object, operation or authority")
    return receipt
