"""Read and exchange the strict, typed subset shared by the two research wires."""

from __future__ import annotations

import hashlib
import json
import re
from fractions import Fraction

from .finite_law import CountMeasure, Probability, RawMass, labels

PERMANSSON = "Permansson.App.TypedRationalJCS.v1"
ENCABULATOR = "Encabulator2.ExactIndentedUTF8.v1"
MAPPING = "Permansson.Research.ExactObject.v1"
MAX_BYTES = 1_048_576
MAX_ITEMS = 131_072
MAX_DIM = 24


def sha(data):
    return hashlib.sha256(data).hexdigest()


def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate key")
        result[key] = value
    return result


def _invalid_number(value):
    raise ValueError("floating point and nonfinite numbers excluded")


def load(raw):
    if type(raw) is not bytes or len(raw) > MAX_BYTES:
        raise ValueError("wire byte limit")
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=_unique_object,
                          parse_float=_invalid_number, parse_constant=_invalid_number)
    except RecursionError as exc:
        raise ValueError("wire nesting limit") from exc


def native_bytes(profile, value):
    if profile not in {PERMANSSON, ENCABULATOR}:
        raise ValueError("unknown native wire")
    nodes = 0

    def prepare(item, depth):
        nonlocal nodes
        nodes += 1
        if depth > 12 or nodes > MAX_ITEMS:
            raise ValueError("wire shape limit")
        if item is None:
            return None
        if type(item) is bool and profile == PERMANSSON:
            return item
        if type(item) is int and abs(item) <= 2**53 - 1:
            return item
        if type(item) is str:
            item.encode("utf-8", "strict")
            return item
        if type(item) is list:
            return [prepare(v, depth + 1) for v in item]
        if type(item) is dict and all(type(k) is str for k in item):
            key_order = (lambda k: k.encode("utf-16-be")) if profile == PERMANSSON else None
            return {k: prepare(item[k], depth + 1) for k in sorted(item, key=key_order)}
        raise ValueError("value outside native wire")

    ordered = prepare(value, 0)
    if profile == PERMANSSON:
        out = json.dumps(ordered, separators=(",", ":"), ensure_ascii=False)
    else:
        out = json.dumps(ordered, indent=2, ensure_ascii=False) + "\n"
    result = out.encode("utf-8")
    if len(result) > MAX_BYTES:
        raise ValueError("wire byte limit")
    return result


def decode(profile, raw):
    result = load(raw)
    if type(result) is not dict or native_bytes(profile, result) != raw:
        raise ValueError("native bytes must be canonical")
    return result


def rational(value):
    if (type(value) is not str or len(value) > 513 or
            not re.fullmatch(r"-?(0|[1-9][0-9]{0,255})(/[1-9][0-9]{0,255})?", value)):
        raise ValueError("expected canonical rational text")
    q = Fraction(value)
    if str(q) != value:
        raise ValueError("rational must be reduced")
    return q


def _axis(domain):
    if type(domain) is not list or len(domain) > MAX_DIM:
        raise ValueError("axis shape outside pilot")
    return labels(domain)


def _list(value):
    if type(value) is not list:
        raise ValueError("expected a JSON array")
    return value


def exact_object(obj):
    """Validate schema-owned semantic fields without dropping raw rows or scale."""
    base = {"kind", "unit", "time"}
    fields = {
        "boolean": {"value"}, "interval": {"lower", "upper"},
        "matrix": {"shape", "rows", "columns", "values"},
        "reward": {"labels", "values"}, "raw_mass": {"labels", "values"},
        "subprobability": {"labels", "values"}, "probability": {"labels", "values"},
        "count_measure": {"labels", "atoms"},
    }
    if type(obj) is not dict or type(obj.get("kind")) is not str or obj["kind"] not in fields:
        raise ValueError("unknown typed object")
    kind = obj["kind"]
    if set(obj) != base | fields[kind] or any(type(obj[k]) is not str or not obj[k] for k in ("time", "unit")):
        raise ValueError("unexpected typed fields, units or time convention")
    if kind == "boolean":
        if type(obj["value"]) is not bool:
            raise ValueError("boolean required")
    elif kind == "interval":
        if rational(obj["lower"]) > rational(obj["upper"]):
            raise ValueError("reversed endpoints")
    elif kind == "matrix":
        rows, columns = _axis(obj["rows"]), _axis(obj["columns"])
        shape = _list(obj["shape"])
        if any(type(n) is not int for n in shape) or shape != [len(rows), len(columns)]:
            raise ValueError("matrix shape differs from axes")
        entries = _list(obj["values"])
        if len(entries) != len(rows):
            raise ValueError("matrix row count")
        for row in entries:
            if len(_list(row)) != len(columns):
                raise ValueError("matrix column count")
            for value in row:
                rational(value)
    elif kind == "count_measure":
        return counts(obj)
    else:
        domain = _axis(obj["labels"])
        values = tuple(rational(x) for x in _list(obj["values"]))
        if len(values) != len(domain):
            raise ValueError("incomplete entries")
        if kind == "probability":
            return Probability(domain, values)
        if kind != "reward":
            result = RawMass(domain, values)
            if kind == "subprobability" and result.total > 1:
                raise ValueError("subprobability exceeds one")
            return result
    return obj


def counts(obj):
    domain = _axis(obj["labels"])
    rows = []
    for row in _list(obj["atoms"]):
        if type(row) is not list or len(row) != 2:
            raise ValueError("expected labeled count pair")
        q = rational(row[1])
        if q.denominator != 1:
            raise ValueError("integral count required")
        rows.append((row[0], q.numerator))
    return CountMeasure(domain, tuple(rows))


def reorder(obj, orders):
    """Apply a consumer-specified label bijection; derive its inverse by label."""
    result = dict(obj)
    exact_object(obj)
    axes = {"rows", "columns"} if obj["kind"] == "matrix" else {"labels"} if "labels" in obj else set()
    if type(orders) is not dict or not set(orders).issubset(axes):
        raise ValueError("unknown label axis")
    for axis, new in orders.items():
        domain = _axis(new)
        old = obj[axis]
        if set(domain) != set(old):
            raise ValueError("order must cover precisely the original labels")
        indexes = [old.index(label) for label in domain]
        result[axis] = list(domain)
        if axis == "rows" or (axis == "labels" and "values" in obj):
            result["values"] = [result["values"][i] for i in indexes]
        elif axis == "columns":
            result["values"] = [[row[i] for i in indexes] for row in result["values"]]
    exact_object(result)
    return result


def exchange(raw, source, target, expected, orders=None):
    """The consumer supplies its source object and desired target axis orders."""
    orders = {} if orders is None else orders
    obj = decode(source, raw)
    exact_object(obj)
    exact_object(expected)
    if native_bytes(PERMANSSON, obj) != native_bytes(PERMANSSON, expected):
        raise ValueError("consumer subject mismatch")
    mapped = reorder(obj, orders)
    encoded = native_bytes(target, mapped)
    inverse = {axis: obj[axis] for axis in orders}
    recovered = reorder(decode(target, encoded), inverse)
    if native_bytes(source, recovered) != raw:
        raise ValueError("lossy conversion")
    identity = native_bytes(PERMANSSON, {"mapping": MAPPING, "subject": expected})
    return encoded, {"mapping": MAPPING, "source_profile": source, "target_profile": target,
                     "target_orders": orders, "source_sha256": sha(raw), "target_sha256": sha(encoded),
                     "semantic_sha256": sha(identity)}


def verify_exchange(source_raw, target_raw, witness, expected, source, target, orders=None):
    if type(witness) is not dict:
        raise ValueError("expected conversion witness")
    output, derived = exchange(source_raw, source, target, expected, orders)
    if derived != witness or output != target_raw:
        raise ValueError("conversion witness does not bind actual bytes")
    return derived
