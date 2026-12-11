"""Registered graph edge for the complete finite state-marked R6 property."""
from .equilibrium_path import compute, verify
from ..proof.equilibrium_path_v2 import emit_source, MODULE

RULE = "R6.complete_state_marked_score.v2"
CONTRACT = "PermanssonResearch.Composition.FiniteMarkedPathPortV2.Guarantee"
DECLARATION = MODULE + ".actual_marked_margin_transport"


def receive(subject):
    result = compute(subject)
    if not verify(subject, result):
        raise ValueError("registered R6 edge failed independent receiving replay")
    return result


def receiving_source(subject, result):
    source, scope = emit_source(subject, result)
    return source, CONTRACT + " " + MODULE + ".subject", DECLARATION, scope
