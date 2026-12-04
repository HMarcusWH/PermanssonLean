"""Closed checkout-only neutral arithmetic contract; no domain input or arbitrary rules."""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from math import lcm
import re
from permansson_app.errors import AppError
from permansson_app.identity import canonical_bytes, semantic_identity, rational_text
from permansson_app.strict_json import strict_loads

REQUEST = "Permansson.Research.CompositionRequest.v1"
RECEIPT = "Permansson.Research.CompositionReceipt.v1"
REGISTRY = "Permansson.Research.ScalarDistanceRules.v1"
BASE_COMMIT = "c1cb76182c3a813298c1b870e2bc142d4bfac824"
BASE_TREE = "59cd574db6b6288e8416df2b9a727187823ea984"
RULES = {"literal_abs_bound": 0, "triangle_bound": 2}
MAX_NODES, MAX_EDGES, MAX_DEPTH = 16, 24, 8
MAX_REQUEST_BYTES, MAX_RECEIPT_BYTES = 32768, 65536
MAX_INPUT_BITS, MAX_COMMON_BITS, MAX_RESULT_BITS, MAX_WORK = 128, 256, 512, 128
TOKEN = re.compile(r"[a-z][a-z0-9_]{0,31}\Z")
RATIO = re.compile(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?\Z")
CONTEXT = {"format": "Permansson.Research.ScalarDistanceSubject.v1",
           "scope": "synthetic_arithmetic", "coordinate_space": "rational_line",
           "property": "absolute_distance", "metric": "abs_rational",
           "normalization": "unscaled", "units": "abstract"}

def require(ok, message):
    if not ok:
        raise AppError("COMPOSITION_CONTRACT", message)

def keys(value, expected):
    require(type(value) is dict and set(value) == set(expected), "missing or extra fields")

def token(value):
    require(type(value) is str and TOKEN.fullmatch(value) is not None, "invalid identifier")
    return value

def ratio(value):
    require(type(value) is str and len(value) <= 320 and RATIO.fullmatch(value) is not None,
            "noncanonical exact rational")
    q = Fraction(value)
    require(rational_text(q) == value, "rational must be reduced")
    require(max(q.numerator.bit_length(), q.denominator.bit_length()) <= MAX_INPUT_BITS,
            "rational exceeds arithmetic scope")
    return q

def bounded_json(raw, maximum):
    try:
        return strict_loads(raw, max_bytes=maximum)
    except RecursionError as exc:
        raise AppError("COMPOSITION_CONTRACT", "excessive JSON nesting") from exc

@dataclass(frozen=True)
class Point:
    name: str
    value: Fraction
    @classmethod
    def parse(cls, raw):
        keys(raw, ("id", "value"))
        return cls(token(raw["id"]), ratio(raw["value"]))
    def wire(self):
        return {"id": self.name, "value": rational_text(self.value)}

@dataclass(frozen=True)
class Subject:
    start: Point
    end: Point
    @classmethod
    def parse(cls, raw):
        keys(raw, (*CONTEXT, "start", "end"))
        require(all(raw[k] == v for k,v in CONTEXT.items()), "unsupported semantic subject")
        return cls(Point.parse(raw["start"]), Point.parse(raw["end"]))
    def wire(self):
        return {**CONTEXT, "start": self.start.wire(), "end": self.end.wire()}
    def identity(self):
        return semantic_identity("composition-scalar-distance-subject", self.wire())

@dataclass(frozen=True)
class Node:
    name: str
    rule: str
    subject: Subject
    parents: tuple[str, ...]
    bound: Fraction
    def wire(self):
        return {"id": self.name, "rule": self.rule, "subject": self.subject.wire(),
                "parents": list(self.parents), "bound": rational_text(self.bound)}

@dataclass(frozen=True)
class Request:
    nodes: tuple[Node, ...]
    def wire(self):
        return {"format": REQUEST, "registry": REGISTRY, "nodes": [n.wire() for n in self.nodes]}
    def identity(self):
        return semantic_identity("composition-request", self.wire())

def parse_request(raw):
    obj = bounded_json(raw, MAX_REQUEST_BYTES)
    keys(obj, ("format", "registry", "nodes"))
    require(obj["format"] == REQUEST and obj["registry"] == REGISTRY, "unknown version or registry")
    seq = obj["nodes"]
    require(type(seq) is list and 1 <= len(seq) <= MAX_NODES, "node limit")
    nodes, depth, points = [], {}, {}
    edges, common = 0, 1
    for item in seq:
        keys(item, ("id", "rule", "subject", "parents", "bound"))
        name, rule = token(item["id"]), item["rule"]
        require(name not in depth, "duplicate node")
        require(type(rule) is str and rule in RULES, "unsupported rule")
        refs = item["parents"]
        require(type(refs) is list and len(refs) == RULES[rule], "wrong premise count")
        parents = tuple(token(p) for p in refs)
        require(len(set(parents)) == len(parents), "duplicate edge")
        require(all(p in depth for p in parents), "missing, forward or cyclic dependency")
        edges += len(parents)
        require(edges <= MAX_EDGES, "edge limit")
        depth[name] = 1 + max((depth[p] for p in parents), default=0)
        require(depth[name] <= MAX_DEPTH, "depth limit")
        subject, bound = Subject.parse(item["subject"]), ratio(item["bound"])
        require(bound >= 0, "negative distance budget")
        for point in (subject.start, subject.end):
            require(point.name not in points or points[point.name] == point.value,
                    "same point identifier with different literal value")
            points[point.name] = point.value
        for q in (subject.start.value, subject.end.value, bound):
            common = lcm(common, q.denominator)
            require(common.bit_length() <= MAX_COMMON_BITS, "common denominator exceeds scope")
        nodes.append(Node(name, rule, subject, parents, bound))
    return Request(tuple(nodes))

def checked_result(q):
    require(type(q) is Fraction and max(q.numerator.bit_length(),q.denominator.bit_length())
            <= MAX_RESULT_BITS, "derived rational exceeds arithmetic scope")
    return q

class WorkBudget:
    """Shared deterministic counter, not OS-level resource isolation."""
    def __init__(self, limit=MAX_WORK):
        require(type(limit) is int and 1 <= limit <= MAX_WORK, "invalid work limit")
        self._remaining = limit
    def charge(self, cost):
        require(type(cost) is int and cost > 0, "invalid work charge")
        require(cost <= self._remaining, "shared work budget exhausted")
        self._remaining -= cost

def digest(record):
    return sha256(canonical_bytes(record)).hexdigest()

def scope():
    return {"scope_status":"STAGED_NUMERIC_ONLY", "lean_status":"NOT_EXECUTED",
            "empirical_identification":"NOT_IDENTIFIED", "scientific_claims_verified":False,
            "origin_authenticated":False, "independent_acceptance":False}

def reference():
    return {"repository":"HMarcusWH/PermanssonLean", "commit":BASE_COMMIT,
            "tree":BASE_TREE, "registry":REGISTRY,
            "provider":"scalar-distance-candidate.v1", "checker":"scalar-distance-checker.v1",
            "identity_status":"REFERENCE_ONLY_NOT_AUTHENTICATED"}

def receipt_bytes(value):
    data = canonical_bytes(value)
    require(len(data) <= MAX_RECEIPT_BYTES, "receipt byte limit")
    return data
