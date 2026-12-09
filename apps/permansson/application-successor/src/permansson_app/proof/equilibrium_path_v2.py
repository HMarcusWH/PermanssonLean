"""Literal finite-state-marked R6 source using the original typed transport theorem."""
from fractions import Fraction

from ..composition_v2.equilibrium_path import compute, parse
from .equilibrium_transport import literal_table, vector, world_lines
from .finite_emit import rational_expr

MODULE = "PermanssonResearch.ApplicationBridge.ReifiedMarkedR6V2"


def emit_source(raw, evidence):
    compute(raw, evidence)
    _, worlds, states, starts, horizon, (p, q, R, C, eps), marks, marking, scores = parse(raw)
    out = ["import PermanssonResearch.Composition.FiniteMarkedPathPortV2",
           f"namespace {MODULE}", "open PermanssonResearch.ApplicationBridge",
           "open PermanssonResearch.ApplicationBridge.EquilibriumTransportReceipt",
           "open PermanssonResearch.Composition.EquilibriumTransport",
           "open PermanssonResearch.Composition.FiniteMarkedPathPortV2",
           "set_option autoImplicit false", "set_option maxRecDepth 16384", "set_option maxHeartbeats 8000000"]
    for name, world in zip(("refWorld", "refActionWorld", "approxWorld", "approxActionWorld"), worlds):
        out.extend(world_lines(name, world))
    ns, nx, m, n = len(worlds[0].strategic), len(worlds[0].world), len(p), len(q)
    def matrix(rows):
        return vector([vector([rational_expr(v) for v in row]) for row in rows]) + " a b"
    def point(y):
        return f"({worlds[0].strategic.index(y[0])}, {worlds[0].world.index(y[1])})"
    def budget(leg):
        return "⟨" + ", ".join(rational_expr(Fraction(leg[k])) for k in ("alpha", "P", "U")) + "⟩"
    marks_table = vector([vector([str(marks.index(marking[s, x])) for x in worlds[0].world])
                          for s in worlds[0].strategic])
    score_table = literal_table((marks,) * (horizon + 1), lambda word: scores[word])
    indexes = " ".join(f"(mark (h ⟨{i}, by decide⟩))" for i in range(horizon + 1))
    prop = "PermanssonResearch.Composition.FiniteMarkedPathPortV2."
    out += [f"def mark (y : State {ns} {nx}) : Fin {len(marks)} := {marks_table} y.1 y.2",
            f"def scoreTable : {' → '.join([f'Fin {len(marks)}'] * (horizon+1) + ['ℚ'])} := {score_table}",
            f"def wordScore (h : History {ns} {nx} {horizon}) : ℚ := scoreTable {indexes}",
            f"def rows : Receipt {ns} {nx} {m} {n} where", "  refBase := refWorld", "  refAction := refActionWorld",
            "  approxBase := approxWorld", "  approxAction := approxActionWorld",
            "  referenceFeasible := rfl", "  approximateFeasible := rfl", "  commonFeasible := rfl",
            "  rowPayoff := fun _ a b => " + matrix(R), "  colPayoff := fun _ b a => " + matrix(C),
            "  rowPolicy := fun _ a => " + vector([rational_expr(v) for v in p]) + " a",
            "  colPolicy := fun _ b => " + vector([rational_expr(v) for v in q]) + " b",
            "  epsilon := " + rational_expr(eps), "  baseErrors := " + budget(evidence["legs"][0]),
            "  treatedErrors := " + budget(evidence["legs"][1]),
            f"def subject : {prop}Subject {ns} {nx} {m} {n} where", "  rows := rows",
            "  comparison := {" + ", ".join(map(point, starts)) + "}", f"  horizon := {horizon}",
            "  score := wordScore", "  nonneg := by decide +kernel", "  le_one := by decide +kernel",
            "  first := " + point(starts[0]), "  second := " + point(starts[1]),
            "  first_mem := by decide +kernel", "  second_mem := by decide +kernel", "  two_starts := by decide +kernel",
            "  referenceMargin := " + rational_expr(Fraction(evidence["reference_margin"])),
            f"theorem premises_checked : decide ({prop}Premises subject) = true := by decide +kernel",
            f"theorem actual_marked_margin_transport : {prop}Guarantee subject := {prop}checked_port subject premises_checked",
            "theorem lower_arithmetic : subject.referenceMargin - (prefixLoss rows.baseErrors subject.horizon +",
            "    prefixLoss rows.treatedErrors subject.horizon) = " + rational_expr(Fraction(evidence["lower"])) +
            " := by decide +kernel", "#print axioms actual_marked_margin_transport", "#print axioms lower_arithmetic",
            f"end {MODULE}"]
    source = "\n".join(out) + "\n"
    if len(source.encode()) > 1024 * 1024:
        raise ValueError("marked-path source exceeds its reflection budget")
    return source, {"module": MODULE, "claim": "ACTUAL_COMPLETE_DOMAIN_FINITE_STATE_MARKED_MARGIN_TRANSPORT",
                    "property": "COMPLETE_BOUNDED_RATIONAL_MARK_WORD_SCORE", "mark_scope": "FIXED_STATE_FUNCTION",
                    "native_lean": "NOT_EXECUTED", "source_bytes": len(source.encode())}
