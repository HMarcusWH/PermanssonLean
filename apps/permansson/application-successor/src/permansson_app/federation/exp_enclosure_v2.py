"""Independent exact check of the selected validated-real scalar exp enclosure.

This is a numerical receiving checker. It does not execute or authenticate the
native provider and does not compile a Lean proof. The provider identity below
is the expected source profile, not an assertion that those bytes ran.

The selected profile is riemann-encabulator-2-validated-real, not either
Encabulator core Interval type. Exact finite Taylor sums and a strict geometric
tail give a rational enclosure of exp(x). Negative inputs use reversed
reciprocals. The source's x <= -127 branch returns [0, 2^-126].

The local profile accepts 0..64 terms, a subset of the native u16 input domain.
Wire endpoints and final enclosure components must fit Rational128. Bounded
Python arithmetic checks the mathematics independently. It does not emulate
every native intermediate-overflow decision. A native error is never evidence
of an enclosure, infeasibility, or successful execution.
"""
from fractions import Fraction
from hashlib import sha256
from math import factorial
import re

from ..errors import AppError
from ..identity import canonical_bytes

REQUEST = "Permansson.App.ScalarExpEnclosureRequest.v2"
RECEIPT = "Permansson.App.ScalarExpEnclosureReceipt.v2"
MAX_TERMS = 64
MAX_SCRATCH_BITS = 16384
I128_MIN = -(1 << 127)
I128_MAX = (1 << 127) - 1
_COMMIT = "488b503371d1d573824d6c4b9493afd468dec7fa"
_RATIONAL = re.compile(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?")
_FIELDS = {"format", "interval", "terms", "threshold"}
_RECEIPT_FIELDS = {
    "format", "request_sha256", "expected_provider", "interval",
    "threshold_relation", "strict_positive_lower", "authority", "scope",
}


class ExpDomainError(ValueError):
    """The request or supplied result is outside the selected scalar domain."""


class ExpCapacityError(ValueError):
    """Exact arithmetic or a represented endpoint exceeds the selected capacity."""


def expected_provider():
    """Return a fresh receiver-owned source description, not execution evidence."""
    return {
        "repository": "HMarcusWH/Riemann-Encabulator-2",
        "commit": _COMMIT,
        "package": "riemann-encabulator-2-validated-real",
        "version": "2.0.0-alpha.1",
        "rust_library": "riemann_encabulator_validated_real",
        "operation": "Interval::exp",
        "scalar": "Rational128",
        "source_blobs": {
            "profiles/validated-real/Cargo.toml":
                "92f62221efd300add46dd5ff98c83f066b61e127",
            "profiles/validated-real/src/elementary.rs":
                "1cd2399f3857e9cd340411d4cb02a6a660c77233",
            "profiles/validated-real/src/lib.rs":
                "e86cfa440da0cd3f78b6818a612650d04fbfe1bf",
            "src/arithmetic/rational128.rs":
                "0c62293f4e88015ef199cb80183e271b8644175f",
        },
    }


def _wide(value):
    if not I128_MIN <= value.numerator <= I128_MAX or value.denominator > I128_MAX:
        raise ExpCapacityError("endpoint does not fit reduced Rational128 components")
    return value


def _rational(text):
    if (type(text) is not str or len(text) > 80
            or _RATIONAL.fullmatch(text) is None):
        raise ExpDomainError("expected bounded canonical rational text")
    value = Fraction(text)
    if str(value) != text:
        raise ExpDomainError("rational text must be reduced and canonical")
    return _wide(value)


def _interval(value):
    if type(value) is not list or len(value) != 2:
        raise ExpDomainError("expected two exact rational interval endpoints")
    lower, upper = map(_rational, value)
    if lower > upper:
        raise ExpDomainError("interval endpoints are reversed")
    return lower, upper


def parse_request(request):
    if type(request) is not dict or set(request) != _FIELDS or request["format"] != REQUEST:
        raise ExpDomainError("unexpected scalar enclosure request fields or format")
    lower, upper = _interval(request["interval"])
    terms = request["terms"]
    if type(terms) is not int or not 0 <= terms <= MAX_TERMS:
        raise ExpDomainError("selected scalar profile requires 0..64 terms")
    threshold = None if request["threshold"] is None else _rational(request["threshold"])
    return lower, upper, terms, threshold


def _scratch(value):
    if max(value.numerator.bit_length(), value.denominator.bit_length()) > MAX_SCRATCH_BITS:
        raise ExpCapacityError("independent exact arithmetic budget exceeded")
    return value


def _point(value, terms):
    if value == 0:
        return Fraction(1), Fraction(1)
    if value <= -127:
        return Fraction(0), Fraction(1, 1 << 126)
    magnitude = abs(value)
    ratio = _scratch(magnitude / (terms + 2))
    if ratio >= 1:
        raise ExpDomainError("Taylor omitted-tail ratio must be strictly below one")

    # Direct powers/factorials are independent of the provider's iterative
    # checked Rational128 term recurrence. The first omitted term is n+1,
    # and every later ratio is at most magnitude/(n+2).
    partial = Fraction(0)
    for degree in range(terms + 1):
        term = _scratch(magnitude ** degree / factorial(degree))
        partial = _scratch(partial + term)
    omitted = _scratch(magnitude ** (terms + 1) / factorial(terms + 1))
    tail = _scratch(omitted / (1 - ratio))
    upper = _scratch(partial + tail)
    if value < 0:
        lower, upper = _scratch(1 / upper), _scratch(1 / partial)
    else:
        lower = partial
    return _wide(lower), _wide(upper)


def reference_enclosure(request):
    """Return the exact selected scalar bracket, with no native execution claim."""
    lower, upper, terms, _ = parse_request(request)
    left = _point(lower, terms)
    if lower == upper:
        return left
    right = _point(upper, terms)
    result = left[0], right[1]
    if result[0] > result[1]:
        raise ExpDomainError("independent scalar enclosure is unordered")
    return result


def verify_enclosure(request, provider_interval):
    """Check separately supplied output against the exact selected source formula.

    The output must match the pinned formula, not merely overlap its bracket.
    Source authentication, native execution, process containment and receiving
    Lean compilation remain separate obligations.
    """
    parsed = parse_request(request)
    actual = _interval(provider_interval)
    expected = reference_enclosure(request)
    if actual != expected:
        raise ExpDomainError("supplied interval differs from the independent enclosure")
    lower, upper = actual
    threshold = parsed[3]
    relation = "NOT_REQUESTED"
    if threshold is not None:
        relation = ("STRICTLY_ABOVE" if lower > threshold else
                    "STRICTLY_BELOW" if upper < threshold else "UNRESOLVED")
    return {
        "format": RECEIPT,
        "request_sha256": sha256(canonical_bytes(request)).hexdigest(),
        "expected_provider": expected_provider(),
        "interval": [str(lower), str(upper)],
        "threshold_relation": relation,
        "strict_positive_lower": lower > 0,
        "authority": {
            "numeric_status": "VERIFIED_EXACT_RATIONAL_ENCLOSURE",
            "native_execution": "NOT_OBSERVED",
            "source_authentication": "NOT_ESTABLISHED",
            "lean_status": "NOT_EXECUTED",
            "production_qualified": False,
        },
        "scope": "SCALAR_EXP_ONLY_NO_PROCESS_OR_POISSON_LAW_CLAIM",
    }


def check_receipt(request, receipt):
    """Reconstruct every receipt field, including fixed non-promotion statuses."""
    if type(receipt) is not dict or set(receipt) != _RECEIPT_FIELDS:
        return False
    try:
        expected = verify_enclosure(request, receipt["interval"])
        return canonical_bytes(receipt) == canonical_bytes(expected)
    except (AppError, ValueError, TypeError, KeyError, OverflowError, RecursionError):
        return False
