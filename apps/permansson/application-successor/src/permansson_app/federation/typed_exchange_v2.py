"""Installed, receiver-owned exact object interchange (I02).

The shared v1 wire profiles retain their byte conventions. This version adds
strict scalar and finite-world envelopes on the local wire, and separates
provider evidence modes. It checks interchange, not provider execution,
origin, theorem applicability or empirical identification. No checkout or
foreign executable is required for these checks.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
import json
import re

from ..errors import AppError
from ..identity import PROFILE as PERMANSSON, canonical_bytes, rational_text
from ..strict_json import strict_loads
from ..versioning import sha40, sha256 as digest

ENCABULATOR = "Encabulator2.ExactIndentedUTF8.v1"
MAPPING = "Permansson.App.ExactObject.v2"
EXECUTION = "Permansson.App.ProviderExecution.v2"
MAX_BYTES = 1_048_576
MAX_ITEMS = 131_072
MAX_DEPTH = 12
MAX_DIM = 24
SHARED = frozenset(("interval", "matrix", "reward", "raw_mass", "subprobability",
                    "probability", "count_measure"))
FIELDS = {
    "boolean": {"value"}, "rational": {"value"}, "interval": {"lower", "upper"},
    "matrix": {"shape", "rows", "columns", "values"}, "reward": {"labels", "values"},
    "signed_score": {"labels", "values"}, "raw_mass": {"labels", "values"},
    "subprobability": {"labels", "values"}, "probability": {"labels", "values"},
    "count_measure": {"labels", "atoms"}, "finite_world": {"model"},
}
MODES = frozenset(("native_numeric", "native_closed", "native_conditional", "source_lean",
                   "receiving_lean", "evidence_reference", "unsupported"))
LEAN_MODES = frozenset(("source_lean", "receiving_lean"))
RECEIVER = "HMarcusWH/PermanssonLean"
FFBBP = "HMarcusWH/FFBBP"
REPOSITORIES = frozenset((RECEIVER, FFBBP, "HMarcusWH/zeta-23-lean",
                         "HMarcusWH/Riemann-Encabulator", "HMarcusWH/Riemann-Encabulator-2"))
STANDARD_AXIOMS = frozenset(("Classical.choice", "Quot.sound", "propext"))


def require(ok, message):
    if not ok:
        raise AppError("TYPED_EXCHANGE_V2", message)


def hash_bytes(raw):
    require(type(raw) is bytes, "expected literal bytes")
    return sha256(raw).hexdigest()


def exact(obj, fields, label):
    require(type(obj) is dict and set(obj) == set(fields), "unexpected " + label + " fields")
    return obj


def text(value, *, max_length=256):
    require(type(value) is str and 0 < len(value) <= max_length and
            not any(0xD800 <= ord(c) <= 0xDFFF for c in value), "invalid bounded text")
    return value


def bounded(value, profile=PERMANSSON):
    """Check the JSON tree before either encoder; reject bool/int aliasing and cycles."""
    require(profile in (PERMANSSON, ENCABULATOR), "unknown wire profile")
    stack = [(value, 0)]
    nodes = 0
    total_chars = 0
    while stack:
        item, depth = stack.pop()
        nodes += 1
        require(nodes <= MAX_ITEMS and depth <= MAX_DEPTH, "wire shape limit")
        kind = type(item)
        if item is None:
            continue
        if kind is bool:
            require(profile == PERMANSSON, "foreign wire has no Boolean value")
        elif kind is int:
            require(abs(item) <= 2**53 - 1, "unsafe JSON integer")
        elif kind is str:
            require(not any(0xD800 <= ord(c) <= 0xDFFF for c in item), "unpaired Unicode surrogate")
            total_chars += len(item)
        elif kind is list:
            require(len(item) <= MAX_ITEMS - nodes - len(stack), "wire item limit")
            stack.extend((v, depth + 1) for v in item)
        elif kind is dict:
            require(len(item) <= (MAX_ITEMS - nodes - len(stack)) // 2 and
                    all(type(k) is str for k in item), "invalid JSON object")
            stack.extend((v, depth + 1) for k, v in item.items())
            stack.extend((k, depth + 1) for k in item)
        else:
            raise AppError("TYPED_EXCHANGE_V2", "unsupported wire value")
        require(total_chars <= MAX_BYTES, "wire character limit")
    return value


def native_bytes(profile, value):
    bounded(value, profile)
    if profile == PERMANSSON:
        # Reuse the installed app's existing typed-rational JCS subset.
        result = canonical_bytes(value)
    else:
        # Mirrors the independent v1 research wire's code-point ordering and LF.
        # This is a byte convention, not a claim that a native executable ran.
        result = (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2,
                             allow_nan=False) + "\n").encode("utf-8")
    require(len(result) <= MAX_BYTES, "wire byte limit")
    return result


def load(raw):
    require(type(raw) is bytes and len(raw) <= MAX_BYTES, "wire byte limit")
    try:
        return strict_loads(raw, max_bytes=MAX_BYTES)
    except RecursionError as exc:
        raise AppError("TYPED_EXCHANGE_V2", "wire nesting limit") from exc


def decode(profile, raw):
    obj = load(raw)
    require(type(obj) is dict and native_bytes(profile, obj) == raw, "noncanonical native bytes")
    return obj


def rational(value):
    require(type(value) is str and len(value) <= 513 and
            re.fullmatch(r"-?(0|[1-9][0-9]{0,255})(/[1-9][0-9]{0,255})?", value),
            "canonical rational text required")
    q = Fraction(value)
    require(rational_text(q) == value, "rational must be reduced")
    return q


def axis(value):
    require(type(value) is list and len(value) <= MAX_DIM, "bounded label axis required")
    for label in value:
        text(label)
    require(len(value) == len(set(value)), "duplicate axis label")
    return value


def array(value):
    require(type(value) is list, "JSON array required")
    return value


def validate_object(obj, profile=PERMANSSON):
    bounded(obj, profile)
    require(type(obj) is dict and type(obj.get("kind")) is str and obj["kind"] in FIELDS,
            "unknown exact object")
    kind = obj["kind"]
    require(profile == PERMANSSON or kind in SHARED, "object not supported on foreign shared wire")
    exact(obj, FIELDS[kind] | {"kind", "unit", "time"}, "typed object")
    text(obj["unit"])
    text(obj["time"])
    if kind == "boolean":
        require(type(obj["value"]) is bool, "Boolean value required")
    elif kind == "rational":
        rational(obj["value"])
    elif kind == "interval":
        require(rational(obj["lower"]) <= rational(obj["upper"]), "reversed interval")
    elif kind == "matrix":
        r, c = axis(obj["rows"]), axis(obj["columns"])
        shape = array(obj["shape"])
        require(len(shape) == 2 and all(type(n) is int for n in shape) and
                shape == [len(r), len(c)], "shape differs from declared axes")
        require(len(array(obj["values"])) == len(r), "matrix row count differs")
        for row in obj["values"]:
            require(len(array(row)) == len(c), "matrix column count differs")
            for v in row:
                rational(v)
    elif kind == "finite_world":
        from ..finite_world import parse_finite_world
        model = parse_finite_world(obj["model"])
        # No implicit normalization, reordering or factorization inference.
        require(native_bytes(PERMANSSON, model.canonical_data()) ==
                native_bytes(PERMANSSON, obj["model"]), "noncanonical finite-world model")
    else:
        domain = axis(obj["labels"])
        if kind == "count_measure":
            for row in array(obj["atoms"]):
                require(type(row) is list and len(row) == 2 and type(row[0]) is str and
                        row[0] in domain, "count atom outside complete domain")
                count = rational(row[1])
                require(count.denominator == 1 and count >= 0, "count must be a natural number")
        else:
            values = [rational(v) for v in array(obj["values"])]
            require(len(values) == len(domain), "incomplete labeled values")
            if kind in ("raw_mass", "subprobability", "probability"):
                require(all(v >= 0 for v in values), "negative mass")
                if kind == "subprobability":
                    require(sum(values, Fraction()) <= 1, "subprobability exceeds one")
                if kind == "probability":
                    require(sum(values, Fraction()) == 1, "probability must sum to one")
    return obj


def _axis_orders(obj, orders):
    require(type(orders) is dict, "explicit axis map required")
    allowed = {"rows", "columns"} if obj["kind"] == "matrix" else ({"labels"} if "labels" in obj else set())
    require(set(orders) <= allowed, "unknown axis")
    for k, value in orders.items():
        require(set(axis(value)) == set(obj[k]), "axis must be a complete bijection")
    return orders


def reorder(obj, orders):
    """Producer traversal by axes. Atom row order and raw mass are preserved."""
    validate_object(obj)
    _axis_orders(obj, orders)
    result = dict(obj)
    for name in ("rows", "columns", "labels"):
        if name not in orders:
            continue
        labels = orders[name]
        indices = [obj[name].index(label) for label in labels]
        result[name] = list(labels)
        if name == "rows" or (name == "labels" and "values" in result):
            result["values"] = [result["values"][i] for i in indices]
        elif name == "columns":
            result["values"] = [[row[i] for i in indices] for row in result["values"]]
    return validate_object(result)


def _witness(source_raw, target_raw, expected, source, target, orders):
    return {"format": MAPPING, "source_profile": source, "target_profile": target,
            "target_orders": {k: list(v) for k, v in orders.items()},
            "source_sha256": hash_bytes(source_raw), "target_sha256": hash_bytes(target_raw),
            "semantic_sha256": hash_bytes(native_bytes(PERMANSSON, {"mapping": MAPPING, "subject": expected}))}


def exchange(raw, source, target, expected, orders=None):
    """Convert only the separately selected exact source object."""
    orders = {} if orders is None else orders
    obj = validate_object(decode(source, raw), source)
    validate_object(expected, source)
    require(native_bytes(PERMANSSON, obj) == native_bytes(PERMANSSON, expected), "receiver subject differs")
    mapped = validate_object(reorder(obj, orders), target)
    encoded = native_bytes(target, mapped)
    return encoded, _witness(raw, encoded, expected, source, target, orders)


def verify_exchange(source_raw, target_raw, witness, expected, source, target, orders=None):
    """Independent label-index reconstruction from the expected object, not producer output."""
    orders = {} if orders is None else orders
    validate_object(expected, source)
    _axis_orders(expected, orders)
    validate_object(decode(source, source_raw), source)
    require(source_raw == native_bytes(source, expected), "receiver source bytes differ")
    found = validate_object(decode(target, target_raw), target)
    derived = dict(expected)
    if expected["kind"] == "matrix":
        rows = orders.get("rows", expected["rows"])
        cols = orders.get("columns", expected["columns"])
        cells = {(r, c): v for r, line in zip(expected["rows"], expected["values"])
                 for c, v in zip(expected["columns"], line)}
        derived.update(rows=rows, columns=cols, values=[[cells[r, c] for c in cols] for r in rows])
        inverse_values = {(r, c): v for r, line in zip(found["rows"], found["values"])
                          for c, v in zip(found["columns"], line)}
        require(cells == inverse_values, "matrix label mapping lost cells")
    elif "labels" in expected:
        labels = orders.get("labels", expected["labels"])
        derived["labels"] = labels
        if "values" in expected:
            values = dict(zip(expected["labels"], expected["values"]))
            derived["values"] = [values[k] for k in labels]
            require(values == dict(zip(found["labels"], found["values"])), "labeled value mapping lost values")
    validate_object(derived, target)
    require(native_bytes(target, derived) == target_raw, "receiver-derived target bytes differ")
    actual = _witness(source_raw, target_raw, expected, source, target, orders)
    require(type(witness) is dict and native_bytes(PERMANSSON, witness) == native_bytes(PERMANSSON, actual),
            "conversion witness differs")
    return actual


def source_pin(source):
    exact(source, ("repository", "commit", "tree"), "source")
    require(type(source["repository"]) is str and source["repository"] in REPOSITORIES, "unknown provider repository")
    sha40(source["commit"])
    sha40(source["tree"])
    return source


def names(items, *, limit=128):
    require(type(items) is list and len(items) <= limit, "bounded name list required")
    for item in items:
        text(item)
    require(len(items) == len(set(items)), "duplicate name")
    return items


def antecedents(items):
    require(type(items) is dict and len(items) <= 128, "bounded antecedent map required")
    for key, value in items.items():
        text(key)
        digest(value)
    return items


def validate_provider_execution(record, *, allowed_axioms):
    """Validate modes and declared evidence only. No caller assertion grants authority.

    Discharge digests are references, not verified proofs. A conditional native
    record remains conditional even when every antecedent has a reference.
    """
    bounded(record)
    exact(record, ("format", "mode", "source", "subject_sha256", "goal_sha256", "result_sha256",
                   "used_antecedents", "discharged_antecedents", "lean"), "provider execution")
    mode = record["mode"]
    require(record["format"] == EXECUTION and type(mode) is str and mode in MODES, "unsupported execution format/mode")
    source = source_pin(record["source"])
    digest(record["subject_sha256"])
    used, discharged = antecedents(record["used_antecedents"]), antecedents(record["discharged_antecedents"])
    require(set(discharged) <= set(used), "foreign discharge reference")
    require(type(allowed_axioms) is frozenset and allowed_axioms <= STANDARD_AXIOMS,
            "receiver axiom policy must be explicit")
    if mode == "unsupported":
        require(record["goal_sha256"] is None and record["result_sha256"] is None, "unsupported mode cannot claim a result")
    else:
        digest(record["result_sha256"])
        if mode in ("native_closed", "native_conditional") or mode in LEAN_MODES:
            digest(record["goal_sha256"])
        else:
            require(record["goal_sha256"] is None, "nonproof mode cannot claim a proved goal")
    if mode == "native_conditional":
        require(bool(used), "conditional proof must retain its antecedents")
    elif mode not in LEAN_MODES:
        require(not used and not discharged, "mode cannot claim premises or discharges")
    if mode in LEAN_MODES:
        lean = exact(record["lean"], ("declaration", "type_sha256", "universes", "axioms"), "Lean evidence")
        text(lean["declaration"], max_length=512)
        digest(lean["type_sha256"])
        names(lean["universes"])
        axioms = names(lean["axioms"])
        require(set(axioms) <= allowed_axioms, "axiom outside receiver policy")
        if source["repository"] == FFBBP:
            require(not allowed_axioms and not axioms, "FFBBP strict policy requires empty axiom set")
        if mode == "receiving_lean":
            require(source["repository"] == RECEIVER, "receiving proof must use local source")
    else:
        require(record["lean"] is None and not allowed_axioms, "non-Lean mode cannot carry Lean evidence")
    return {"status": "CONTRACT_ONLY", "mode": mode, "used_antecedents": dict(used),
            "unverified_discharge_references": dict(discharged), "proof_verified": False,
            "origin_authenticated": False, "permission_to_execute": False,
            "independent_acceptance": False, "release_authorized": False,
            "empirical_identification": False}
