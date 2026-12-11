"""Installed exact receiving checks for selected external arithmetic candidates.

These independent checks do not imply that Node, Rust, a native proof verifier
or Lean ran. Explicit external dispatch goes through the aggregate supervisor;
an unavailable backend raises, without silently substituting local arithmetic.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from importlib.resources import files

from ..engines.lp_types import parse_lp
from ..errors import AppError
from ..identity import canonical_bytes
from ..receipts.lp import INFEASIBLE, OPTIMAL, check_farkas_certificate, check_lp_certificate
from .typed_exchange_v2 import ENCABULATOR, PERMANSSON, native_bytes, rational

REQUEST = "Permansson.App.ExternalArithmeticRequest.v2"
RECEIPT = "Permansson.App.ExternalArithmeticCheck.v2"
PROFILES = frozenset({"i64", "i128", "i128-to-i64", "metered"})


def require(ok, message):
    if not ok:
        raise AppError("EXTERNAL_ARITHMETIC_V2", message)


def _dot(left, right):
    return sum((a * b for a, b in zip(left, right, strict=True)), Fraction())


def _vector(value, size):
    require(type(value) is list and len(value) == size, "exact vector dimensions differ")
    return tuple(rational(v) for v in value)


def _matrix(value):
    require(type(value) is list and 1 <= len(value) <= 24 and type(value[0]) is list
            and 1 <= len(value[0]) <= 24, "selected native matrix dimensions are 1..24")
    return tuple(_vector(row, len(value[0])) for row in value)


def _endpoint(q, profile, *, output=False):
    bits = 64 if profile == "i64" or (output and profile == "i128-to-i64") else 128
    if profile == "metered":
        require(max(abs(q.numerator).bit_length(), q.denominator.bit_length()) <= 512,
                "metered rational exceeds 512-bit selected capacity")
    else:
        require(-(1 << (bits - 1)) <= q.numerator < 1 << (bits - 1)
                and q.denominator < 1 << (bits - 1), "rational endpoint exceeds selected integer width")


def standard_form(original):
    """The existing shift/slack/sign map, installed without research imports."""
    lp = parse_lp(original)
    n, m = len(lp.variables), len(lp.A)
    require(0 < m <= 24 and n + m <= 24, "Node LP expansion exceeds 24 variables/rows")
    problem = {
        "objective": [str(-v) for v in lp.c] + ["0"] * m,
        "constraints": [[str(v) for v in row] + [str(int(i == k)) for k in range(m)]
                        for i, row in enumerate(lp.A)],
        "rhs": [str(v) for v in lp.b],
    }
    for row in [problem["objective"], problem["rhs"], *problem["constraints"]]:
        for value in row:
            rational(value)
    native_bytes(ENCABULATOR, problem)
    return {"model": lp.semantic_id(), "rows": list(lp.row_labels),
            "columns": ["variable:" + v for v in lp.variables] + ["slack:" + r for r in lp.row_labels],
            "problem": problem}


def reflect_lp(original, mapped, witness):
    """Validate the external certificate and the independently held original LP."""
    require(mapped == standard_form(original), "LP identity, row order or affine coordinate mapping differs")
    lp = parse_lp(original)
    n, m = len(lp.variables), len(lp.A)
    p = mapped["problem"]
    matrix = tuple(_vector(row, n + m) for row in p["constraints"])
    rhs, cost = _vector(p["rhs"], m), _vector(p["objective"], n + m)
    fields = {"optimal": {"kind", "primal", "dual"}, "infeasible": {"kind", "dual"},
              "unbounded": {"kind", "primal", "ray"}}
    require(type(witness) is dict and type(witness.get("kind")) is str
            and fields.get(witness["kind"]) == set(witness), "unsupported exact LP witness")
    kind = witness["kind"]
    goal = {"problem": p, "type": {"optimal": "linearProgramOptimal", "infeasible": "linearProgramInfeasible",
                                   "unbounded": "linearProgramUnbounded"}[kind]}
    if kind != "infeasible":
        primal = _vector(witness["primal"], n + m)
        require(min(primal) >= 0 and tuple(_dot(row, primal) for row in matrix) == rhs,
                "invalid primal point or slack")
    if kind == "unbounded":
        ray = _vector(witness["ray"], n + m)
        require(min(ray) >= 0 and all(_dot(row, ray) == 0 for row in matrix)
                and _dot(cost, ray) < 0, "invalid strict improving ray")
        point = tuple(primal[i] + lp.lower[i] for i in range(n))
        direction = ray[:n]
        # Recheck original coordinates, including bounds, both directions of
        # equality rows, and the original objective sense.
        require(all(point[i] >= lp.lower[i] and direction[i] >= 0
                    and (lp.upper[i] is None or point[i] <= lp.upper[i] and direction[i] == 0)
                    for i in range(n)), "unbounded witness violates original bounds")
        for _, row, relation, bound in lp.original_rows:
            base, change = _dot(row, point), _dot(row, direction)
            require((base <= bound and change <= 0) if relation == "<=" else
                    (base >= bound and change >= 0) if relation == ">=" else
                    (base == bound and change == 0), "ray violates an original constraint")
        improvement = _dot(lp.coeffs, direction)
        require(improvement > 0 if lp.maximize else improvement < 0, "wrong original objective direction")
        certificate = {"format": "Permansson.App.LPUnboundedWitness.v2", "model": lp.semantic_id(),
                       "point": list(map(str, point)), "ray": list(map(str, direction)),
                       "objective_direction": str(improvement)}
        return {"status": "ORIGINAL_UNBOUNDED_WITNESS_CHECKED", "goal": goal,
                "unbounded_certificate": certificate, "legacy_receipt": None, "proof_status": "NOT_EXECUTED"}
    dual = _vector(witness["dual"], m)
    transpose = tuple(_dot(column, dual) for column in zip(*matrix, strict=True))
    dual_value = _dot(rhs, dual)
    if kind == "infeasible":
        require(min(transpose) >= 0 and dual_value < 0, "false equality-form Farkas witness")
        receipt = {"format": INFEASIBLE, "model_semantic_identity": lp.semantic_id(),
                   "multiplier": list(map(str, dual))}
        checked = check_farkas_certificate(lp, receipt)
    else:
        value = _dot(cost, primal)
        require(all(a <= b for a, b in zip(transpose, cost, strict=True)) and dual_value == value,
                "invalid dual or nonzero objective gap")
        goal.update(point=list(map(str, primal)), value=str(value))
        receipt = {"format": OPTIMAL, "model_semantic_identity": lp.semantic_id(),
                   "primal": [str(v + lo) for v, lo in zip(primal[:n], lp.lower, strict=True)],
                   "dual": [str(-q) for q in dual],
                   "objective_value": str((lp.offset - value) * (1 if lp.maximize else -1))}
        checked = check_lp_certificate(lp, receipt)
    return {"status": checked["status"], "goal": goal, "legacy_receipt": receipt, "receiver_check": checked}


def gram_mapping(request):
    """Explicit principal-coordinate restriction of c(xxᵀ - yyᵀ)."""
    require(set(request) == {"format", "operation", "labels", "left", "right", "coefficient", "mask", "norm"}
            and request["norm"] == "euclidean_squared", "unknown Gram fields or norm")
    labels = request["labels"]
    require(type(labels) is list and 1 <= len(labels) <= 24
            and all(type(v) is str and 0 < len(v) <= 128 for v in labels)
            and len(labels) == len(set(labels)), "Gram coordinates must be explicit and unique")
    left, right = _vector(request["left"], len(labels)), _vector(request["right"], len(labels))
    mask = request["mask"]
    require(type(mask) is list and len(mask) == len(labels) and all(type(v) is bool for v in mask)
            and any(mask), "nonempty exact Gram coordinate mask required")
    coefficient = rational(request["coefficient"])
    require(coefficient > 0, "selected signed-Gram construction requires a positive coefficient")
    selected = [i for i, include in enumerate(mask) if include]
    x, y = tuple(left[i] for i in selected), tuple(right[i] for i in selected)
    square, cross = _dot(x, x), _dot(x, y)
    determinant = square * _dot(y, y) - cross * cross
    require(determinant > 0, "zero Gram gap or dependent vectors: no selected negative certificate")
    vector = tuple(square * b - cross * a for a, b in zip(x, y, strict=True))
    matrix = tuple(tuple(coefficient * (a * b - y[i] * y[j]) for j, b in enumerate(x))
                   for i, a in enumerate(x))
    quadratic = _dot(vector, tuple(_dot(row, vector) for row in matrix))
    norm_squared = _dot(vector, vector)
    require(quadratic < 0 and norm_squared > 0, "Gram witness is not strictly negative")
    full = [Fraction()] * len(labels)
    for i, component in zip(selected, vector, strict=True):
        full[i] = component
    full_quadratic = coefficient * (_dot(left, full) ** 2 - _dot(right, full) ** 2)
    require(full_quadratic == quadratic, "masked witness does not lift to original coordinates")
    goal = {"type": "notPositiveSemidefinite", "matrix": [list(map(str, row)) for row in matrix],
            "witness": list(map(str, vector)), "quadraticValue": str(quadratic)}
    for row in [*goal["matrix"], goal["witness"], [goal["quadraticValue"], str(norm_squared)]]:
        for value in row:
            rational(value)
    return {"native_request": {"left": list(map(str, x)), "right": list(map(str, y)),
                               "coefficient": str(coefficient)},
            "selected_labels": [labels[i] for i in selected], "mask": mask,
            "norm": request["norm"], "norm_squared": str(norm_squared),
            "gram_determinant": str(determinant), "goal": goal,
            "original_witness": list(map(str, full)), "original_quadratic_value": str(full_quadratic)}


def prepare_request(request):
    native_bytes(PERMANSSON, request)
    require(type(request) is dict and request.get("format") == REQUEST
            and type(request.get("operation")) is str, "invalid arithmetic request")
    operation = request["operation"]
    if operation == "matrix_product":
        require(set(request) == {"format", "operation", "profile", "left", "right"}
                and type(request["profile"]) is str and request["profile"] in PROFILES, "unknown arithmetic profile")
        left, right = _matrix(request["left"]), _matrix(request["right"])
        require(len(left[0]) == len(right), "matrix inner dimensions differ")
        for row in (*left, *right):
            for value in row:
                _endpoint(value, request["profile"])
        return {"profile": request["profile"], "shape": [len(left), len(right), len(right[0])],
                "left": request["left"], "right": request["right"]}
    if operation == "linear_program":
        require(set(request) == {"format", "operation", "original"}, "unknown LP request fields")
        return standard_form(request["original"])
    if operation == "signed_gram":
        return gram_mapping(request)
    raise AppError("EXTERNAL_ARITHMETIC_V2", "unregistered arithmetic operation")


def check_candidate(request, candidate):
    """Check supplied mathematical data without executing or trusting a provider."""
    mapped = prepare_request(request)
    native_bytes(PERMANSSON, candidate)
    require(type(candidate) is dict, "exact candidate object required")
    operation = request["operation"]
    if operation == "matrix_product":
        require(set(candidate) == {"matrix"}, "unknown matrix result fields")
        left, right, result = _matrix(request["left"]), _matrix(request["right"]), _matrix(candidate["matrix"])
        expected = tuple(tuple(_dot(row, col) for col in zip(*right, strict=True)) for row in left)
        require(result == expected, "matrix candidate differs from independent exact multiplication")
        for row in result:
            for value in row:
                _endpoint(value, request["profile"], output=True)
        checked = {"matrix": candidate["matrix"], "profile": request["profile"], "shape": mapped["shape"],
                   "native_intermediate_overflow_observed": False}
    elif operation == "linear_program":
        require(set(candidate) == {"mapped", "witness"}, "unknown LP candidate fields")
        checked = reflect_lp(request["original"], candidate["mapped"], candidate["witness"])
    else:
        require(set(candidate) == {"goal", "selected_labels", "mask", "norm"}
                and all(canonical_bytes(candidate[key]) == canonical_bytes(mapped[key])
                        for key in candidate),
                "Gram goal, labels, mask or norm differs from original input")
        checked = mapped
    return {"format": RECEIPT, "status": "INDEPENDENT_CANDIDATE_CHECKED", "operation": operation,
            "request_sha256": sha256(canonical_bytes(request)).hexdigest(),
            "candidate_sha256": sha256(canonical_bytes(candidate)).hexdigest(), "result": checked,
            "authority": {"native_execution_observed": False, "native_proof_verified": False,
                          "receiving_lean_executed": False, "origin_authenticated": False,
                          "independent_math_certification": False, "aggregate_enforcement_qualified": False,
                          "permission_to_execute": False, "release_authorized": False}}


def execute(request, *, dispatch, expectation, provider_root=None, limits=None,
            provision=None, cancellation_fd=None):
    """Explicit preprovisioned provider route; never fall back to local checking."""
    prepared = prepare_request(request)
    require(dispatch in ("installed", "provider_root"), "explicit provider dispatch required")
    if dispatch == "installed":
        require(provider_root is None, "installed dispatch cannot accept a provider-root override")
        provider_root = files("permansson_app").joinpath("data/providers/encabulator_v2")
    else:
        require(provider_root is not None, "explicit provider root is missing")
    from .provider_artifacts_v2 import verify_installation
    installation = verify_installation(provider_root, expectation)
    from .worker_supervisor_v2 import execute_registered_pipeline
    profile = (request["profile"] if request["operation"] == "matrix_product" else request["operation"])
    data = canonical_bytes({"request": request, "prepared": prepared,
                            "installation_sha256": installation["inventory_sha256"]})
    return execute_registered_pipeline("encabulator-v2-" + profile.replace("_", "-"), data, limits,
                                       provision=provision, cancellation_fd=cancellation_fd)
