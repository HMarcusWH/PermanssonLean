"""Finite rational input profile for uniformization of a homogeneous tick kernel."""

from dataclasses import dataclass
from fractions import Fraction
from math import lcm
import re

from .identity import semantic_identity

PROFILE = "finite.poisson_uniformization.interval.candidate.v1"
SCOPES = {
    "endpoint": "homogeneous_tick_kernel_endpoint_series",
    "killed": "homogeneous_tick_kernel_killed_series",
    "signed_endpoint": "homogeneous_tick_kernel_bounded_signed_series",
    "error": "conditional_common_clock_error_expression",
    "margin": "conditional_common_clock_margin_expression",
}
_NUMBER = re.compile(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?")


def rational(value):
    if type(value) is not str or len(value) > 20 or not _NUMBER.fullmatch(value):
        raise ValueError("expected bounded canonical rational text")
    x = Fraction(value)
    if str(x) != value or max(x.numerator.bit_length(), x.denominator.bit_length()) > 24:
        raise ValueError("rational exceeds canonical input profile")
    return x


def unit(value):
    x = rational(value)
    if not 0 <= x <= 1:
        raise ValueError("probability or normalized score outside [0,1]")
    return x


def vector(values, size):
    if type(values) is not list or len(values) != size:
        raise ValueError("vector dimension mismatch")
    return tuple(unit(v) for v in values)


def probability_row(values, size):
    row = vector(values, size)
    if sum(row) != 1:
        raise ValueError("probability row must sum to one")
    return row


@dataclass(frozen=True)
class Subject:
    kind: str
    x: Fraction
    order: int
    threshold: Fraction
    digest: str
    kernel: tuple = ()
    initial: tuple = ()
    score: tuple = ()
    region: tuple = ()
    errors: tuple = ()
    margin: Fraction = Fraction(0)
    score_bound: Fraction = Fraction(1)


def parse(request):
    if type(request) is not dict:
        raise ValueError("expected request object")
    kind = request.get("quantity")
    extra = {
        "endpoint": {"kernel", "initial", "score"},
        "signed_endpoint": {"kernel", "initial", "score", "score_bound"},
        "killed": {"kernel", "initial", "region"},
        "error": {"baseline"},
        "margin": {"baseline", "intervention", "reference_margin"},
    }
    common = {"profile", "quantity", "clock_rate", "time", "order", "threshold"}
    if (type(kind) is not str or kind not in extra or set(request) != common | extra[kind]
            or request["profile"] != PROFILE):
        raise ValueError("unsupported request shape or capability")
    rate, time = rational(request["clock_rate"]), rational(request["time"])
    order = request["order"]
    if rate <= 0 or time < 0 or type(order) is not int or not 0 <= order <= 64:
        raise ValueError("require a positive rate, nonnegative time and order in [0,64]")
    x = rate * time
    if x >= order + 2:
        raise ValueError("truncation budget cannot establish a geometric tail ratio below one")
    args = (kind, x, order, rational(request["threshold"]),
            semantic_identity(PROFILE, request)["sha256"])
    if kind in {"error", "margin"}:
        def ledger(role):
            obj = request[role]
            if type(obj) is not dict or set(obj) != {"initial_tv", "tick_tv"}:
                raise ValueError("expected role-specific initial and tick TV bounds")
            return unit(obj["initial_tv"]), unit(obj["tick_tv"])
        if kind == "error":
            return Subject(*args, errors=(ledger("baseline"),))
        margin = rational(request["reference_margin"])
        if not -1 <= margin <= 1:
            raise ValueError("reference margin outside normalized difference range")
        return Subject(*args, errors=(ledger("baseline"), ledger("intervention")), margin=margin)
    kernel = request["kernel"]
    if type(kernel) is not list or not 1 <= len(kernel) <= 8:
        raise ValueError("kernel must have one to eight finite states")
    size = len(kernel)
    rows = tuple(probability_row(row, size) for row in kernel)
    initial = probability_row(request["initial"], size)
    # This bounds exact numerator growth over all 64 matrix multiplications.
    denominator = lcm(*(p.denominator for row in rows for p in row))
    if denominator.bit_length() > 24:
        raise ValueError("kernel common denominator exceeds arithmetic budget")
    if kind == "endpoint":
        return Subject(*args, kernel=rows, initial=initial, score=vector(request["score"], size))
    if kind == "signed_endpoint":
        bound = rational(request["score_bound"])
        scores = request["score"]
        if type(scores) is not list or len(scores) != size or bound < 0:
            raise ValueError("signed scores require a nonnegative absolute bound and one score per state")
        score = tuple(rational(v) for v in scores)
        if any(abs(v) > bound for v in score):
            raise ValueError("score exceeds its declared absolute bound")
        return Subject(*args, kernel=rows, initial=initial, score=score, score_bound=bound)
    region = request["region"]
    if type(region) is not list or len(region) != size or any(type(v) is not bool for v in region):
        raise ValueError("region must be a Boolean mask in the declared kernel order")
    return Subject(*args, kernel=rows, initial=initial, region=tuple(region))


def decision(lo, hi, cut):
    if cut < lo:
        return "PROVED_GREATER"
    if hi <= cut:
        return "PROVED_AT_MOST"
    return "UNRESOLVED"


def envelope(subject, interval, details):
    low, high = interval
    return {
        "profile": PROFILE,
        "subject_sha256": subject.digest,
        "scope": SCOPES[subject.kind],
        "mode": "RESEARCH_RATIONAL_INTERVAL",
        "interval": [str(low), str(high)],
        "strict_threshold_decision": decision(low, high, subject.threshold),
        "details": details,
    }
