"""Versioned exact objects and receiver-owned, reversible wire conversions.

This installed adapter reuses the application's canonical encoder and finite
model parser. The historic research wire remains unchanged. This module checks
bytes and their declared mathematical types; it neither runs a provider nor
authenticates its origin. All expected objects and axis orders belong to the
receiver, never to an untrusted conversion witness.
"""
from __future__ import annotations

from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
import re

from ..errors import AppError
from ..finite_world import exact_result, parse_finite_world
from ..identity import PROFILE as PERMANSSON, canonical_bytes, semantic_identity
from ..strict_json import strict_loads

ENCABULATOR = "Encabulator2.ExactIndentedUTF8.v1"
OBJECT = "Permansson.App.TypedObject.v2"
MAPPING = "Permansson.App.TypedExchange.v2"
MAX_BYTES = 1_048_576
MAX_ITEMS = 131_072
MAX_DEPTH = 16
MAX_DIM = 24
MAX_ATOMS = 4096
MAX_LABEL = 256
KINDS = frozenset({
    "rational", "interval", "matrix", "count_measure", "raw_mass",
    "subprobability", "probability", "signed_score", "boolean", "model",
})
MODEL_PROFILE = "Permansson.App.FiniteStrategicWorld.v1"
MODEL_CHRONOLOGY = "action_world_update"
_RATIONAL = re.compile(r"-?(?:0|[1-9][0-9]{0,255})(?:/[1-9][0-9]{0,255})?")


def require(condition, message):
    if not condition:
        raise AppError("TYPED_EXCHANGE_V2", message)


def digest(raw):
    require(type(raw) is bytes, "digest requires literal bytes")
    return sha256(raw).hexdigest()


def _json_shape(value, *, boolean=True):
    """Bound work before calling the shared recursive canonical encoder."""
    pending = [(value, 0)]
    count = 0
    while pending:
        item, depth = pending.pop()
        count += 1
        require(depth <= MAX_DEPTH and count <= MAX_ITEMS, "JSON shape exceeds wire budget")
        kind = type(item)
        if item is None:
            continue
        if kind is bool:
            require(boolean, "native Encabulator Boolean wire is unsupported")
        elif kind is int:
            require(abs(item) <= 2**53 - 1, "unsafe JSON integer")
        elif kind is str:
            require(len(item) <= MAX_BYTES, "string exceeds wire budget")
            try:
                item.encode("utf-8", "strict")
            except UnicodeError as exc:
                raise AppError("TYPED_EXCHANGE_V2", "invalid Unicode scalar value") from exc
        elif kind is list:
            require(len(item) <= MAX_ITEMS, "array exceeds wire budget")
            pending.extend((child, depth + 1) for child in item)
        elif kind is dict:
            require(len(item) <= MAX_ITEMS and all(type(k) is str for k in item),
                    "JSON object requires bounded string keys")
            pending.extend((child, depth + 1) for child in item.values())
            pending.extend((key, depth + 1) for key in item)
        else:
            require(False, "unsupported JSON value or implicit numeric conversion")
        require(count + len(pending) <= MAX_ITEMS, "JSON shape exceeds wire budget")


def native_bytes(profile, value):
    """Encode the existing strict native profiles without changing their bytes."""
    require(type(profile) is str and profile in (PERMANSSON, ENCABULATOR),
            "unknown native wire")
    _json_shape(value, boolean=profile == PERMANSSON)
    if profile == PERMANSSON:
        result = canonical_bytes(value)
    else:
        def ordered(item):
            if type(item) is dict:
                return {key: ordered(item[key]) for key in sorted(item)}
            if type(item) is list:
                return [ordered(child) for child in item]
            return item
        result = (json.dumps(ordered(value), indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    require(len(result) <= MAX_BYTES, "encoded bytes exceed wire budget")
    return result


def decode(profile, raw):
    require(type(raw) is bytes and len(raw) <= MAX_BYTES, "wire requires bounded bytes")
    try:
        value = strict_loads(raw, max_bytes=MAX_BYTES)
    except RecursionError as exc:
        raise AppError("TYPED_EXCHANGE_V2", "JSON nesting exceeds wire budget") from exc
    require(type(value) is dict and native_bytes(profile, value) == raw,
            "native input must be a canonical JSON object")
    return value


def rational(text):
    """The pilot's 256-decimal-digit subset of the existing exact-result parser."""
    require(type(text) is str and len(text) <= 513 and _RATIONAL.fullmatch(text) is not None,
            "expected bounded canonical rational text")
    return exact_result(text)


def _text(value, label):
    require(type(value) is str and 0 < len(value) <= MAX_LABEL, "invalid " + label)
    return value


def _axis(value):
    require(type(value) is list and len(value) <= MAX_DIM, "invalid axis dimensions")
    for label in value:
        _text(label, "axis label")
    require(len(set(value)) == len(value), "duplicate axis label")
    return value


def _vector(value, length):
    require(type(value) is list and len(value) == length, "vector dimension differs from axis")
    return tuple(rational(entry) for entry in value)


def exact_object(value):
    """Return a detached, validated object; never normalize masses or rational text."""
    # Also catches surrogates, floats, unsafe integers, cycles and exotic containers.
    native_bytes(PERMANSSON, value)
    require(type(value) is dict and type(value.get("kind")) is str and value["kind"] in KINDS,
            "unsupported exact object")
    kind = value["kind"]
    variants = {
        "rational": {"value"},
        "boolean": {"value"},
        "interval": {"lower", "upper"},
        "matrix": {"shape", "rows", "columns", "values"},
        "count_measure": {"labels", "atoms"},
        "raw_mass": {"labels", "values"},
        "subprobability": {"labels", "values"},
        "probability": {"labels", "values"},
        "signed_score": {"labels", "values", "absolute_bound"},
        "model": {"model_profile", "chronology", "model"},
    }
    require(set(value) == {"format", "kind", "unit", "time"} | variants[kind]
            and value["format"] == OBJECT, "unexpected versioned object fields")
    _text(value["unit"], "unit")
    _text(value["time"], "time convention")
    if kind == "boolean":
        require(type(value["value"]) is bool, "Boolean is distinct from an integer")
    elif kind == "rational":
        rational(value["value"])
    elif kind == "interval":
        require(rational(value["lower"]) <= rational(value["upper"]), "reversed interval")
    elif kind == "matrix":
        rows, columns = _axis(value["rows"]), _axis(value["columns"])
        shape = value["shape"]
        require(type(shape) is list and len(shape) == 2 and all(type(n) is int for n in shape)
                and shape == [len(rows), len(columns)], "matrix shape differs from labeled axes")
        entries = value["values"]
        require(type(entries) is list and len(entries) == len(rows), "matrix row count differs")
        for row in entries:
            _vector(row, len(columns))
    elif kind == "count_measure":
        domain, atoms = _axis(value["labels"]), value["atoms"]
        require(type(atoms) is list and len(atoms) <= MAX_ATOMS, "count-row budget exceeded")
        for atom in atoms:
            require(type(atom) is list and len(atom) == 2 and type(atom[0]) is str
                    and atom[0] in domain, "count atom lies outside its declared domain")
            number = rational(atom[1])
            require(number >= 0 and number.denominator == 1, "count must be a natural number")
        # Repeated labels and zero rows are literal data. Do not aggregate or drop them.
    elif kind == "model":
        require(value["model_profile"] == MODEL_PROFILE and value["chronology"] == MODEL_CHRONOLOGY,
                "unsupported model type or chronology")
        model = parse_finite_world(value["model"])
        require(canonical_bytes(value["model"]) == canonical_bytes(model.canonical_data()),
                "model must use reduced rationals and canonical complete row order")
    else:
        domain = _axis(value["labels"])
        entries = _vector(value["values"], len(domain))
        if kind == "signed_score":
            bound = rational(value["absolute_bound"])
            require(bound >= 0 and all(abs(x) <= bound for x in entries),
                    "signed score exceeds its absolute bound")
        else:
            require(all(x >= 0 for x in entries), "negative measure mass")
            total = sum(entries, Fraction())
            if kind == "probability":
                require(total == 1, "probability total must be one")
            elif kind == "subprobability":
                require(total <= 1, "subprobability total exceeds one")
    return deepcopy(value)


def _axes(value):
    if value["kind"] == "matrix":
        return {key: value[key] for key in ("rows", "columns")}
    if value["kind"] == "model":
        return value["model"]["states"]
    return {"labels": value["labels"]} if "labels" in value else {}


def _permutations(value, orders):
    axes = _axes(value)
    require(type(orders) is dict and set(orders).issubset(axes), "unknown target axis")
    result = {}
    for axis, target in orders.items():
        target = _axis(target)
        source = axes[axis]
        require(len(target) == len(source) and set(target) == set(source),
                "permutation must cover the entire original labeled axis")
        forward = [source.index(label) for label in target]
        inverse = [target.index(label) for label in source]
        require(all(forward[inverse[i]] == i for i in range(len(source))), "noninvertible axis")
        result[axis] = {"from": list(source), "to": list(target),
                        "forward": forward, "inverse": inverse}
    return result


def reorder(value, orders):
    source = exact_object(value)
    maps = _permutations(source, orders)
    result = deepcopy(source)
    if source["kind"] == "model":
        raw = result["model"]
        for axis, mapping in maps.items():
            raw["states"][axis] = mapping["to"]
        positions = {axis: {label: i for i, label in enumerate(domain)}
                     for axis, domain in raw["states"].items()}
        fields = {"s": "strategic", "x": "world", "a": "actions", "xp": "world"}
        for collection, keys in (("feasible", ("s", "x")), ("alpha", ("s", "x")),
                                 ("P", ("s", "x", "a")), ("U", ("s", "x", "a", "xp"))):
            raw[collection].sort(key=lambda row: tuple(positions[fields[k]][row[k]] for k in keys))
        for row in raw["feasible"]:
            row["actions"].sort(key=positions["actions"].__getitem__)
        # Reuse the original model parser to check the complete supports and feasibility.
        result["model"] = parse_finite_world(raw).canonical_data()
    else:
        for axis, mapping in maps.items():
            result[axis] = mapping["to"]
        if source["kind"] == "matrix":
            rows = maps.get("rows", {}).get("forward", list(range(len(source["rows"]))))
            columns = maps.get("columns", {}).get("forward", list(range(len(source["columns"]))))
            result["values"] = [[source["values"][i][j] for j in columns] for i in rows]
        elif "labels" in maps and "values" in source:
            result["values"] = [source["values"][i] for i in maps["labels"]["forward"]]
        # Count atom rows retain literal sequence and multiplicity, even when labels reorder.
    return exact_object(result)


def exchange(source_raw, source_profile, target_profile, expected, orders=None):
    """Map only the exact independently held receiver subject and requested axes."""
    desired = {} if orders is None else orders
    received = exact_object(decode(source_profile, source_raw))
    subject = exact_object(expected)
    require(canonical_bytes(received) == canonical_bytes(subject), "receiver subject differs")
    maps = _permutations(subject, desired)
    target = reorder(subject, desired)
    target_raw = native_bytes(target_profile, target)
    inverse_orders = {axis: entry["from"] for axis, entry in maps.items()}
    recovered = reorder(decode(target_profile, target_raw), inverse_orders)
    require(native_bytes(source_profile, recovered) == source_raw, "conversion loses original bytes")
    witness = {
        "format": MAPPING, "source_profile": source_profile, "target_profile": target_profile,
        "source_sha256": digest(source_raw), "target_sha256": digest(target_raw),
        "semantic_sha256": semantic_identity(MAPPING, subject)["sha256"],
        "target_semantic_sha256": semantic_identity(MAPPING, target)["sha256"],
        "permutations": maps,
    }
    return target_raw, witness


def verify_exchange(source_raw, target_raw, witness, expected, source_profile, target_profile, orders=None):
    """Recompute the conversion using receiver parameters; no witness-selected routing."""
    actual, derived = exchange(source_raw, source_profile, target_profile, expected, orders)
    require(type(target_raw) is bytes and actual == target_raw, "target bytes differ")
    require(type(witness) is dict and native_bytes(PERMANSSON, witness) == native_bytes(PERMANSSON, derived),
            "conversion witness differs from the independent conversion")
    return derived
