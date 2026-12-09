"""Registered graph edge for full-domain actual common-clock R7 intervals."""
from .clock_margin import compute, verify
from ..proof.clock_margin_v2 import emit_source, MODULE

RULE = "R7.complete_common_clock_margin.v2"
CONTRACT = "PermanssonResearch.ContinuousTime.FullDomainIntervalPortV2.Guarantee"
DECLARATION = MODULE + ".actual_complete_domain_margin"


def receive(subject):
    result = compute(subject)
    if not verify(subject, result):
        raise ValueError("registered R7 edge failed independent receiving replay")
    return result


def receiving_source(subject, result):
    source, scope = emit_source(subject, result)
    return source, CONTRACT + " " + MODULE + ".subject", DECLARATION, scope
