"""Finite stationary marked protocols with observed, point-restarted states."""

from dataclasses import dataclass
from fractions import Fraction
from math import lcm
import re

from .identity import semantic_identity

PROFILE = "finite.intervention_history_quotient.numeric.candidate.v1"
_NAME = re.compile(r"[A-Za-z0-9_.-]{1,48}")
_FIELDS = {
    "profile", "states", "labels", "marks", "baseline", "readouts", "rows", "initial",
    "stage", "horizon", "pair", "comparison",
}


def _names(values, limit, *, empty=False):
    if (type(values) is not list or len(values) > limit or (not values and not empty)
            or any(type(v) is not str or not _NAME.fullmatch(v) for v in values)
            or len(set(values)) != len(values)):
        raise ValueError("invalid or duplicate name in finite domain")
    return tuple(values)


def _mapping(d, domain):
    if type(d) is not dict or set(d) != set(domain):
        raise ValueError("incomplete or unexpected finite mapping")
    return d


def _prob(v):
    if type(v) is not str or len(v) > 18 or not re.fullmatch(r"[0-9]+(?:/[1-9][0-9]*)?", v):
        raise ValueError("expected bounded rational probability text")
    p = Fraction(v)
    if str(p) != v or not 0 <= p <= 1 or p.denominator.bit_length() > 24:
        raise ValueError("invalid probability")
    return p


@dataclass(frozen=True)
class Subject:
    states: tuple
    labels: tuple
    marks: tuple
    baseline: str
    readouts: dict
    rows: dict
    initial: dict
    stage: int
    horizon: int
    pair: tuple
    comparison: tuple
    digest: str


def parse(request):
    if type(request) is not dict or set(request) != _FIELDS or request["profile"] != PROFILE:
        raise ValueError("unsupported history profile or request fields")
    states = _names(request["states"], 12)
    labels = _names(request["labels"], 6)
    marks = _names(request["marks"], 8)
    baseline = request["baseline"]
    if type(baseline) is not str or baseline not in labels:
        raise ValueError("missing baseline label")
    readouts = _mapping(request["readouts"], states)
    if any(type(q) is not str or not _NAME.fullmatch(q) for q in readouts.values()):
        raise ValueError("invalid readout")
    initial = {s: _prob(v) for s, v in _mapping(request["initial"], states).items()}
    if sum(initial.values()) != 1:
        raise ValueError("initial mass must total one")
    rows = {}
    denominator = lcm(*(p.denominator for p in initial.values()))
    for j, by_state in _mapping(request["rows"], labels).items():
        rows[j] = {}
        for s, edges in _mapping(by_state, states).items():
            if type(edges) is not list or not 1 <= len(edges) <= len(marks) * len(states):
                raise ValueError("invalid marked transition row size")
            row = {}
            for edge in edges:
                if type(edge) is not list or len(edge) != 3:
                    raise ValueError("invalid marked transition")
                m, z, value = edge
                if m not in marks or z not in states or (m, z) in row:
                    raise ValueError("unknown or duplicate marked destination")
                row[m, z] = _prob(value)
                denominator = lcm(denominator, row[m, z].denominator)
                if denominator.bit_length() > 40:
                    raise ValueError("transition arithmetic budget exceeded")
            if sum(row.values()) != 1:
                raise ValueError("transition mass must total one")
            rows[j][s] = tuple((m,z,p) for (m,z),p in row.items() if p)
    stage, horizon = request["stage"], request["horizon"]
    if (type(stage) is not int or not 0 <= stage <= 32 or
            type(horizon) is not int or not 0 <= horizon <= 16):
        raise ValueError("stage or horizon exceeds profile")
    edge_count = sum(len(row) for by_state in rows.values() for row in by_state.values())
    if (max(horizon, 1) * len(marks)**horizon * edge_count > 250_000
            or len(labels) * len(marks)**horizon > 4096):
        raise ValueError("complete marked-law budget exceeded")
    pair = request["pair"]
    if type(pair) is not list or len(pair) != 2 or any(s not in states for s in pair):
        raise ValueError("expected two restart states")
    comparison = _names(request["comparison"], len(states))
    if any(s not in states for s in comparison):
        raise ValueError("unknown comparison state")
    return Subject(states, labels, marks, baseline, dict(readouts), rows, initial,
                   stage, horizon, tuple(pair), comparison,
                   semantic_identity(PROFILE, request)["sha256"])
