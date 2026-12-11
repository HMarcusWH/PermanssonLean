"""Finite history evidence with an independently checked refinement trace.

The original producer and backward/pair-elimination checker retain authority
for numerical results. Added trace checks bind every refinement, including the
readout seed and the final stable classes, for literal Lean reflection.
"""
from ..engines.history_quotient import _group, _totals, produce
from ..history_contract import parse
from ..identity import canonical_bytes
from ..strict_json import MAX_BYTES
from .history_quotient import _class_mass, _same, check as check_original

FORMAT = "Permansson.App.HistoryEvidence.v2"
MODULE = "PermanssonResearch.ApplicationBridge.HistoryQuotientReceiptV2"


def _trace(subject):
    blocks = _group(subject.states, subject.readouts.__getitem__)
    trace = [blocks]
    for _ in subject.states:
        classes = {state: i for i, block in enumerate(blocks) for state in block}
        keys = {x: (classes[x], tuple(_totals(subject, j, x, classes)
                                      for j in subject.labels)) for x in subject.states}
        refined = _group(subject.states, keys.__getitem__)
        if refined == blocks:
            return trace
        trace.append(refined)
        blocks = refined
    raise ValueError("finite refinement exceeded the strict partition bound")


def _partition(subject, blocks):
    if (type(blocks) is not list or not 1 <= len(blocks) <= len(subject.states)
            or any(type(block) is not list or not block for block in blocks)):
        return None
    flat = [state for block in blocks for state in block]
    if (any(type(state) is not str for state in flat)
            or len(flat) != len(subject.states) or set(flat) != set(subject.states)):
        return None
    order = {state: i for i, state in enumerate(subject.states)}
    if (any(block != sorted(block, key=order.__getitem__) for block in blocks)
            or blocks != sorted(blocks, key=lambda block: order[block[0]])):
        return None
    return {state: i for i, block in enumerate(blocks) for state in block}


def _check_trace(subject, trace, final):
    if type(trace) is not list or not 1 <= len(trace) <= len(subject.states):
        return False
    classes = [_partition(subject, blocks) for blocks in trace]
    if any(value is None for value in classes) or trace[-1] != final:
        return False
    for x in subject.states:
        for y in subject.states:
            if (classes[0][x] == classes[0][y]) != (subject.readouts[x] == subject.readouts[y]):
                return False
    for i, blocks in enumerate(trace[:-1]):
        if len(trace[i+1]) <= len(blocks):
            return False
        totals = {x: tuple(_class_mass(subject, j, x, mark, block)
                           for j in subject.labels for mark in subject.marks for block in blocks)
                  for x in subject.states}
        for x in subject.states:
            for y in subject.states:
                expected = classes[i][x] == classes[i][y] and totals[x] == totals[y]
                if (classes[i+1][x] == classes[i+1][y]) != expected:
                    return False
    return True


def _envelope(subject, result, trace):
    return {
        "format": FORMAT,
        "subject_sha256": subject.digest,
        "result": result,
        "refinement_trace": trace,
        "verification": {
            "numeric_status": "VERIFIED_EXACT_RATIONAL",
            "lean_status": "NOT_EXECUTED",
            "lean_module": MODULE,
            "property_scope": "ALL_MARKS_AND_DECLARED_TERMINAL_READOUT",
            "label_scope": "ALL_DECLARED_LABELS_FEASIBLE_AT_EVERY_STATE",
            "schedule_scope": "FIXED_FINITE_LABEL_SCHEDULES",
            "model_scope": "DECLARED_FINITE_STATIONARY_MARKOV_SUFFICIENT_PROTOCOL",
            "restart_scope": "POSITIVE_BASELINE_SUPPORT_AT_DECLARED_COMMON_STAGE",
            "richness": "NOT_ESTABLISHED",
            "empirical_identification": "NOT_IDENTIFIED",
            "production_ready": False,
        },
    }


def verify(subject, receipt):
    try:
        if len(canonical_bytes(subject)) > MAX_BYTES or type(receipt) is not dict:
            return False
        parsed = parse(subject)
        result, trace = receipt["result"], receipt["refinement_trace"]
        return (check_original(subject, result)
                and _check_trace(parsed, trace, result["classes"])
                and _same(receipt, _envelope(parsed, result, trace)))
    except (ValueError, TypeError, KeyError, ZeroDivisionError, OverflowError, RecursionError):
        return False


def compute(subject, expected=None):
    if len(canonical_bytes(subject)) > MAX_BYTES:
        raise ValueError("history request exceeds the application input budget")
    parsed = parse(subject)
    result = produce(subject)
    receipt = _envelope(parsed, result, _trace(parsed))
    if not verify(subject, receipt):
        raise ValueError("independent full history and refinement check failed")
    if expected is not None and (not verify(subject, expected) or not _same(receipt, expected)):
        raise ValueError("history evidence receipt mismatch")
    return receipt
