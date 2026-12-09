"""Kernel witnesses for the exact closed obligation changed by each mutant.

A failed Lean invocation alone cannot establish semantic rejection: elaboration,
opaque reduction, missing instances, and resource exhaustion can all fail before
the proposed claim is decided.  This module builds an independently successful
proof of the negation, retaining the mutant's literal model definitions verbatim.
It does not classify failures or grant qualification itself.
"""
from __future__ import annotations

import re


OBLIGATIONS = {
    "history_rational": "support_checked",
    "history_unstable_one_tick": "support_checked",
    "belief_tree": "receipt_checked",
    "belief_absent_policy": "absent",
    "identified_exact": "selected_models",
    "identified_counts": "selected_models",
    "outer_interval": "upper_dual",
    "outer_triangle": "upper_dual",
}


def negative_witness_source(case: str, mutant: str) -> str:
    """Prove the negation of the mutant's selected literal theorem statement.

    The receiving fixture inventory is closed.  No caller supplies a substitute
    predicate, proof text, or theorem name.  The complete source prefix before
    that theorem is reused byte for byte, including the semantic mutation.
    """
    try:
        obligation = OBLIGATIONS[case]
    except KeyError as exc:
        raise ValueError("unsupported mathematical negative witness case") from exc
    namespaces = re.findall(r"^namespace ([A-Za-z_][A-Za-z0-9_.]*)\s*$", mutant, re.M)
    if len(namespaces) != 1:
        raise ValueError("receiving witness requires exactly one explicit namespace")
    namespace = namespaces[0]
    pattern = re.compile(
        rf"^theorem {re.escape(obligation)}\s*:\s*(.*?)\s*:=", re.M | re.S)
    matches = list(pattern.finditer(mutant))
    if len(matches) != 1:
        raise ValueError("the exact closed mutated obligation is missing or ambiguous")
    match = matches[0]
    predicate = match.group(1).strip()
    if not predicate or re.search(r"^(?:theorem|def|namespace|end)\b", predicate, re.M):
        raise ValueError("mutated obligation is not one closed receiving statement")
    if mutant.count(f"end {namespace}") != 1:
        raise ValueError("receiving namespace terminator is missing or ambiguous")
    # The affine receiver deliberately unfolds its feasibility predicate before
    # asking Lean to synthesize its finite decision procedure.
    unfold = "  unfold dualFeasible\n" if case.startswith("outer_") else ""
    return (
        mutant[:match.start()]
        + "-- This theorem negates the exact mutated receiving obligation below.\n"
        + f"-- Mutated obligation: {obligation}\n"
        + "theorem semantic_counterexample : ¬ (\n"
        + predicate + "\n) := by\n"
        + unfold + "  decide +kernel\n"
        + "#print axioms semantic_counterexample\n"
        + f"end {namespace}\n"
    )
