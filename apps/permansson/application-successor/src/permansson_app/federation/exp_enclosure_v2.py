"""Independent scalar exp replay for one pinned Encabulator arithmetic contract.

This is a receiver-side exact numeric check, not a native execution, Lean proof,
ODE/CTMC certificate, or admission of a foreign toolchain. The response is a
normalized receiver wire object, not a claimed native serialization. No provider
program is launched. The checked arithmetic follows the selected signed i128
rational profile including the unreduced addition/subtraction intermediates.
"""
from __future__ import annotations

from fractions import Fraction
from math import gcd

from ..errors import AppError
from ..identity import rational_text
from .typed_exchange_v2 import (PERMANSSON, bounded, decode, exact, hash_bytes, native_bytes, rational, require)

REQUEST = "Permansson.App.EncabulatorExpRequest.v2"
RESPONSE = "Permansson.App.EncabulatorExpResponse.v2"
RECEIPT = "Permansson.App.EncabulatorExpReceipt.v2"
SOURCE = ("HMarcusWH/Riemann-Encabulator-2", "488b503371d1d573824d6c4b9493afd468dec7fa", "24cbf774bccb938875b2f7c09977b2480762d5e1")
BLOBS = {
    "profiles/validated-real/src/elementary.rs":"1cd2399f3857e9cd340411d4cb02a6a660c77233",
    "profiles/validated-real/src/lib.rs":"e86cfa440da0cd3f78b6818a612650d04fbfe1bf",
    "src/wide.rs":"d94b11d09aba6dde3c1a139bc7b54cfbc192c57c",
    "src/arithmetic/rational128.rs":"0c62293f4e88015ef199cb80183e271b8644175f",
}
I128_MIN = -(1 << 127)
I128_MAX = (1 << 127) - 1
MAX_TERMS = 65535
ONE = Fraction(1)
ZERO = Fraction(0)


class CapacityError(ArithmeticError):
    pass


class DomainError(ArithmeticError):
    pass


def _i128(n):
    if n < I128_MIN or n > I128_MAX:
        raise CapacityError("signed i128 capacity")
    return n


def _wide(q):
    _i128(q.numerator)
    if not 1 <= q.denominator <= I128_MAX:
        raise CapacityError("positive i128 denominator capacity")
    return q


def _add_sub(x,y,subtract=False):
    # The pinned kernel checks scaled numerators before gcd reduction.
    common = gcd(x.denominator,y.denominator)
    lhs_scale = y.denominator // common
    rhs_scale = x.denominator // common
    lhs = _i128(x.numerator * lhs_scale)
    rhs = _i128(y.numerator * rhs_scale)
    n = _i128(lhs-rhs if subtract else lhs+rhs)
    remaining = gcd(abs(n),common)
    d = _i128(rhs_scale * (y.denominator // remaining))
    return _wide(Fraction(n // remaining,d))


def _mul(x,y):
    # Complete cross-cancellation makes the product components reduced.
    return _wide(x*y)


def _div(x,y):
    if not y:
        raise DomainError("division by zero")
    # Complete cross-cancellation, with positive denominator. The reduced
    # signed-i128/positive-i128 test is stricter than unsigned scratch width.
    return _wide(x/y)


def _point(value,degree):
    if value == 0:
        return ONE,ONE
    if value <= -127:
        return ZERO,Fraction(1,1<<126)
    negative = value < 0
    magnitude = _wide(-value) if negative else value
    ratio = _div(magnitude,Fraction(degree+2))
    if ratio >= ONE:
        raise DomainError("strict Taylor-tail ratio not satisfied")
    term = total = ONE
    # Explicitly retain the checked multiplication before the checked division.
    for i in range(1,degree+1):
        term = _div(_mul(term,magnitude),Fraction(i))
        total = _add_sub(total,term)
    omitted = _div(_mul(term,magnitude),Fraction(degree+1))
    tail = _div(omitted,_add_sub(ONE,ratio,subtract=True))
    upper = _add_sub(total,tail)
    return (_div(ONE,upper),_div(ONE,total)) if negative else (total,upper)


def selected_source():
    return dict(repository=SOURCE[0],commit=SOURCE[1],tree=SOURCE[2],blobs=dict(BLOBS))


def _request(request):
    bounded(request)
    exact(request,("format","source","interval","terms"),"scalar exp request")
    require(request["format"]==REQUEST and request["source"]==selected_source(),"foreign exponential profile or source")
    interval=exact(request["interval"],("lower","upper"),"exponential input interval")
    lo,hi=rational(interval["lower"]),rational(interval["upper"])
    require(lo<=hi,"reversed exponential input interval")
    terms=request["terms"]
    require(type(terms) is int and 0<=terms<=MAX_TERMS,"terms must be u16")
    # Input rationals must already be in the provider's canonical wide domain;
    # rejection here is distinct from a replayed arithmetic overflow.
    require(all(I128_MIN<=v.numerator<=I128_MAX and 1<=v.denominator<=I128_MAX for v in (lo,hi)),"input outside Rational128")
    return lo,hi,terms


def derive_exp_response(request):
    """Predict the exact normalized response on the selected arithmetic profile."""
    lo,hi,terms=_request(request)
    response=dict(format=RESPONSE,request_sha256=hash_bytes(native_bytes(PERMANSSON,request)),status="ENCLOSURE",interval=None)
    try:
        a,b=_point(lo,terms)
        if lo!=hi:
            _,b=_point(hi,terms)
        response["interval"]={"lower":rational_text(a),"upper":rational_text(b)}
    except CapacityError:
        response["status"]="OVERFLOW"
    except DomainError:
        response["status"]="INVALID_DOMAIN"
    return response


def verify_exp_response(request, response_raw):
    """Bind supplied normalized response bytes to a separately selected request.

    No producer-controlled execution flag is accepted. Even successful matching
    error predictions do not become mathematical values. This does not establish
    that the supplied response originated from a Rust executable.
    """
    expected=derive_exp_response(request)
    observed=decode(PERMANSSON,response_raw)
    exact(observed,tuple(expected),"normalized scalar exp response")
    require(native_bytes(PERMANSSON,expected)==response_raw,"response does not match exact selected arithmetic")
    return {"format":RECEIPT,"request_sha256":expected["request_sha256"],"response_sha256":hash_bytes(response_raw),
            "status":"MATCHED_NUMERIC_ENCLOSURE" if expected["status"]=="ENCLOSURE" else "MATCHED_NONVALUE_RESPONSE",
            "response_status":expected["status"],"interval":expected["interval"],
            "provider_execution_observed":False,"origin_authenticated":False,"proof_verified":False,
            "native_admitted":False,"ctmc_or_regime_certificate":False}


def compare_threshold(request,response_raw,threshold):
    """Only strict separation from a rational threshold gives a decided sign."""
    cut=rational(threshold)
    verified=verify_exp_response(request,response_raw)
    interval=verified["interval"]
    if interval is None:
        relation="UNRESOLVED_NONVALUE"
    else:
        a,b=rational(interval["lower"]),rational(interval["upper"])
        relation="STRICTLY_BELOW" if b<cut else "STRICTLY_ABOVE" if a>cut else "UNRESOLVED"
    return {"relation":relation,"threshold":threshold,"response_sha256":verified["response_sha256"],"proof_verified":False}
