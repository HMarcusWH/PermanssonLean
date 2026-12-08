"""Consumer-side affine LP translation and independent certificate reflection."""

from fractions import Fraction

from permansson_app.engines.lp_types import parse_lp
from permansson_app.receipts.lp import (
    INFEASIBLE,
    OPTIMAL,
    check_farkas_certificate,
    check_lp_certificate,
)

from .wire import rational


def standard_form(original):
    """Build the exact Node LP input from the receiver's original-coordinate LP."""
    lp = parse_lp(original)
    n, m = len(lp.variables), len(lp.A)
    if m == 0 or m > 24 or n + m > 24:
        raise ValueError("unsupported Node LP dimensions after adding slacks")
    problem = {
        "objective": [str(-v) for v in lp.c] + ["0"] * m,
        "constraints": [
            [str(v) for v in row] + [str(int(i == k)) for k in range(m)] for i, row in enumerate(lp.A)
        ],
        "rhs": [str(v) for v in lp.b],
    }
    for row in [problem["objective"], problem["rhs"], *problem["constraints"]]:
        for value in row:
            rational(value)
    return {
        "model": lp.semantic_id(),
        "rows": list(lp.row_labels),
        "columns": ["variable:" + v for v in lp.variables] + ["slack:" + r for r in lp.row_labels],
        "problem": problem,
    }


def _vector(fields, key, size):
    seq = fields[key]
    if type(seq) is not list or len(seq) != size:
        raise ValueError("wrong " + key + " shape")
    return tuple(map(rational, seq))


def _dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), Fraction())


def reflect(original, mapped, witness):
    """Check the native equations, independently check the frozen original receipt."""
    if mapped != standard_form(original):
        raise ValueError("LP model, coordinates or row identities differ")
    lp = parse_lp(original)
    n, m = len(lp.variables), len(lp.A)
    p = mapped["problem"]
    matrix = [tuple(map(rational, row)) for row in p["constraints"]]
    rhs = tuple(map(rational, p["rhs"]))
    cost = tuple(map(rational, p["objective"]))
    fields = {
        "optimal": {"kind", "primal", "dual"},
        "infeasible": {"kind", "dual"},
        "unbounded": {"kind", "primal", "ray"},
    }
    if (
        type(witness) is not dict
        or not isinstance(kind := witness.get("kind"), str)
        or fields.get(kind) != set(witness)
    ):
        raise ValueError("unsupported LP witness")
    goal = {
        "problem": p,
        "type": {
            "optimal": "linearProgramOptimal",
            "unbounded": "linearProgramUnbounded",
            "infeasible": "linearProgramInfeasible",
        }[kind],
    }
    if kind != "infeasible":
        w = _vector(witness, "primal", n + m)
        if min(w) < 0 or tuple(_dot(row, w) for row in matrix) != rhs:
            raise ValueError("foreign primal or slack invalid")
    if kind == "unbounded":
        ray = _vector(witness, "ray", n + m)
        if min(ray) < 0 or any(_dot(row, ray) for row in matrix) or _dot(cost, ray) >= 0:
            raise ValueError("invalid improving ray")
        return {"goal": goal, "receiver_check": None, "status": "unbounded_witness_checked"}
    dual = _vector(witness, "dual", m)
    transposed = tuple(_dot(col, dual) for col in zip(*matrix, strict=True))
    dual_value = _dot(rhs, dual)
    if kind == "infeasible":
        if min(transposed) < 0 or dual_value >= 0:
            raise ValueError("invalid equality-form Farkas witness")
        receipt = {
            "format": INFEASIBLE,
            "model_semantic_identity": lp.semantic_id(),
            "multiplier": list(map(str, dual)),
        }
        checked = check_farkas_certificate(lp, receipt)
    else:
        foreign_min = _dot(cost, w)
        if (
            any(left > right for left, right in zip(transposed, cost, strict=True))
            or dual_value != foreign_min
        ):
            raise ValueError("invalid equality-form dual or nonzero duality gap")
        goal.update(point=list(map(str, w)), value=str(foreign_min))
        original_value = (lp.offset - foreign_min) * (1 if lp.maximize else -1)
        receipt = {
            "format": OPTIMAL,
            "model_semantic_identity": lp.semantic_id(),
            "primal": [str(z + lo) for z, lo in zip(w[:n], lp.lower, strict=True)],
            "dual": [str(-q) for q in dual],
            "objective_value": str(original_value),
        }
        checked = check_lp_certificate(lp, receipt)
    return {"goal": goal, "receipt": receipt, "receiver_check": checked, "status": checked["status"]}
