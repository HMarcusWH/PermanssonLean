"""Exact two-sided affine certificates on a bounded real polytope.

The two supplied LP certificates are independently checked by the existing LP
receipt verifier. They establish extrema over every real point in the declared
linear domain once the emitted receiving theorem is compiled. No finite grid,
observational identification, compatible-set inclusion, or coverage guarantee
is inferred. A compatible family needs a separate actual inclusion theorem.

This module supplies a checker and literal Lean source candidate, not an LP
solver or a compiler execution service.
"""
from fractions import Fraction
from hashlib import sha256

from ..engines.lp_types import parse_lp
from ..errors import AppError
from ..finite_world import exact_ratio, exact_result
from ..identity import canonical_bytes
from ..receipts.lp import check_lp_certificate

FORMAT = "Permansson.App.AffineOuterSetRequest.v2"
RECEIPT = "Permansson.App.AffineOuterSetReceipt.v2"
MODULE = "PermanssonResearch.Identification.OuterSet.CertifiedBounds"
NAMESPACE = "PermanssonResearch.Identification.OuterSet"
MAX_REQUEST_BYTES = 131072
MAX_CERT_COMPONENT_BITS = 2048
MAX_SOURCE_BYTES = 512 * 1024
_FIELDS = {"format", "model", "effect_offset", "certificates"}


def _error(message):
    raise AppError("OUTER_SET_INPUT", message)


def _certificate_numbers(certificate):
    if (type(certificate) is not dict or set(certificate) !=
            {"format", "model_semantic_identity", "primal", "dual", "objective_value"}):
        _error("expected a complete original-coordinate optimal LP certificate")
    for field in ("primal", "dual"):
        if type(certificate[field]) is not list:
            _error("certificate vectors must be lists")
    numbers = [*certificate["primal"], *certificate["dual"], certificate["objective_value"]]
    for text in numbers:
        if type(text) is not str or len(text) > 1236:
            _error("certificate component exceeds selected wire capacity")
        value = exact_result(text)
        if max(value.numerator.bit_length(), value.denominator.bit_length()) > MAX_CERT_COMPONENT_BITS:
            _error("certificate component exceeds selected arithmetic capacity")


def _parse(request):
    if type(request) is not dict or set(request) != _FIELDS or request["format"] != FORMAT:
        _error("unexpected affine outer-set envelope")
    if len(canonical_bytes(request)) > MAX_REQUEST_BYTES:
        _error("outer-set request exceeds byte budget")
    upper = parse_lp(request["model"])
    if not upper.maximize or any(bound is None for bound in upper.upper):
        _error("declare a maximize-form affine target and finite upper bounds for every variable")
    if canonical_bytes(request["model"]) != canonical_bytes(upper.normalized_payload()):
        _error("outer-set model must use canonical reduced rational inputs")
    offset = exact_ratio(request["effect_offset"])
    if str(offset) != request["effect_offset"]:
        _error("effect offset must be reduced canonical rational text")
    if type(request["certificates"]) is not dict or set(request["certificates"]) != {"lower", "upper"}:
        _error("both independently bound lower and upper certificates are required")
    lower_raw = upper.normalized_payload()
    lower_raw["objective"]["sense"] = "minimize"
    lower = parse_lp(lower_raw)
    for certificate in request["certificates"].values():
        _certificate_numbers(certificate)
    return lower, upper, offset


def check(request):
    """Check all rows, original coordinates and both matching primal/dual gaps."""
    lower, upper, offset = _parse(request)
    certificates = request["certificates"]
    low_checked = check_lp_certificate(lower, certificates["lower"])
    high_checked = check_lp_certificate(upper, certificates["upper"])
    low = exact_result(certificates["lower"]["objective_value"]) + offset
    high = exact_result(certificates["upper"]["objective_value"]) + offset
    # Keep outputs within the existing exact-result envelope.
    low = exact_result(str(low))
    high = exact_result(str(high))
    if low > high:
        _error("certified lower bound exceeds upper bound")
    direction = "POSITIVE" if low > 0 else "NEGATIVE" if high < 0 else "UNRESOLVED"
    absolute_lower = low if low > 0 else -high if high < 0 else Fraction(0)
    return {
        "format": RECEIPT,
        "request_sha256": sha256(canonical_bytes(request)).hexdigest(),
        "scope": "ALL_REAL_POINTS_IN_DECLARED_BOUNDED_AFFINE_POLYTOPE",
        "model_semantic_identity": upper.semantic_id(),
        "coordinate_dimension": len(upper.variables),
        "normalized_constraint_count": len(upper.A),
        "normalized_row_labels": list(upper.row_labels),
        "outer_domain_nonempty": True,
        "signed_lower": str(low),
        "signed_upper": str(high),
        "lower_witness": list(certificates["lower"]["primal"]),
        "upper_witness": list(certificates["upper"]["primal"]),
        "direction_in_outer_domain": direction,
        "uniform_absolute_lower_bound": str(absolute_lower),
        "certificate_checks": {"lower": low_checked, "upper": high_checked},
        "receiving_theorem": NAMESPACE + ".certified_outer_bounds",
        "authority": {
            "numeric_status": "VERIFIED_EXACT_RATIONAL_PRIMAL_DUAL",
            "lean_status": "NOT_EXECUTED",
            "compatible_set_inclusion": "NOT_ESTABLISHED",
            "statistical_coverage": "NOT_ESTABLISHED",
            "empirical_identification": "NOT_IDENTIFIED",
            "production_qualified": False,
        },
    }


def verify_receipt(request, receipt):
    """Reconstruct the complete receipt, including source identity and authority."""
    try:
        return (type(receipt) is dict
                and canonical_bytes(receipt) == canonical_bytes(check(request)))
    except (AppError, ValueError, TypeError, KeyError, OverflowError, RecursionError):
        return False


def emit_source(request, receipt):
    """Emit the actual rational model and certificates as a Lean source candidate.

    The theorem quantifies over real competitors in the complete declared
    bounded polytope. The source remains a candidate until compiler replay.
    """
    if not verify_receipt(request, receipt):
        _error("receiving source requires the exact independently checked receipt")
    _, upper, offset = _parse(request)
    certificates = request["certificates"]
    from ..proof.control_emit import _fin_case
    from ..proof.finite_emit import rational_expr

    n, m = len(upper.variables), len(upper.A)

    def vector(name, values):
        return (f"def {name} : Fin {len(values)} → ℚ := fun j => "
                + _fin_case("j", [rational_expr(v) for v in values], len(values)))

    rows = [_fin_case("j", [rational_expr(v) for v in row], n) for row in upper.A]
    namespace = "OuterSet_" + receipt["request_sha256"]
    lines = [
        f"import {MODULE}",
        "open PermanssonResearch.ApplicationBridge.LinearProgramReceipt",
        "open PermanssonResearch.Identification.OuterSet",
        "set_option autoImplicit false",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 2000000",
        f"namespace {namespace}",
        f"-- Exact request SHA-256: {receipt['request_sha256']}",
        f"def matrix : Fin {m} → Fin {n} → ℚ := fun i j => "
            + _fin_case("i", rows, m),
        vector("rhs", upper.b),
        vector("coefficients", upper.coeffs),
        vector("lower", upper.lower),
        vector("upper", upper.upper),
        vector("lowerPoint", tuple(exact_result(v) for v in certificates["lower"]["primal"])),
        vector("upperPoint", tuple(exact_result(v) for v in certificates["upper"]["primal"])),
        vector("lowerDual", tuple(exact_result(v) for v in certificates["lower"]["dual"])),
        vector("upperDual", tuple(exact_result(v) for v in certificates["upper"]["dual"])),
        f"def offset : ℚ := {rational_expr(offset)}",
        "theorem lower_box : ∀ j, lower j ≤ lowerPoint j ∧ lowerPoint j ≤ upper j := by decide +kernel",
        "theorem upper_box : ∀ j, lower j ≤ upperPoint j ∧ upperPoint j ≤ upper j := by decide +kernel",
        "theorem lower_primal : primalFeasible matrix rhs (fun j => lowerPoint j - lower j) := by",
        "  unfold primalFeasible; decide +kernel",
        "theorem upper_primal : primalFeasible matrix rhs (fun j => upperPoint j - lower j) := by",
        "  unfold primalFeasible; decide +kernel",
        "theorem lower_dual : dualFeasible matrix (fun j => -coefficients j) lowerDual := by",
        "  unfold dualFeasible; decide +kernel",
        "theorem upper_dual : dualFeasible matrix coefficients upperDual := by",
        "  unfold dualFeasible; decide +kernel",
        "theorem lower_gap : objective (fun j => -coefficients j) (fun j => lowerPoint j - lower j) =",
        "    dualBound rhs lowerDual := by unfold objective dualBound; decide +kernel",
        "theorem upper_gap : objective coefficients (fun j => upperPoint j - lower j) =",
        "    dualBound rhs upperDual := by unfold objective dualBound; decide +kernel",
        "theorem exact_bounds :",
        "    (∃ x, OuterDomain matrix rhs lower upper x) ∧",
        f"    ∀ x : Fin {n} → ℝ, OuterDomain matrix rhs lower upper x →",
        f"      (({rational_expr(exact_result(receipt['signed_lower']))}) : ℝ) ≤ affineValue coefficients offset x ∧",
        f"      affineValue coefficients offset x ≤ (({rational_expr(exact_result(receipt['signed_upper']))}) : ℝ) := by",
        "  have h := certified_outer_bounds matrix rhs coefficients lower upper offset",
        "    lowerPoint upperPoint lowerDual upperDual lower_box upper_box",
        "    lower_primal upper_primal lower_dual upper_dual lower_gap upper_gap",
        f"  have hl : affineValue coefficients offset (fun j => (lowerPoint j : ℝ)) =",
        f"      (({rational_expr(exact_result(receipt['signed_lower']))}) : ℝ) := by",
        "    norm_num [affineValue, coefficients, offset, lowerPoint, Fin.sum_univ_succ]",
        f"  have hu : affineValue coefficients offset (fun j => (upperPoint j : ℝ)) =",
        f"      (({rational_expr(exact_result(receipt['signed_upper']))}) : ℝ) := by",
        "    norm_num [affineValue, coefficients, offset, upperPoint, Fin.sum_univ_succ]",
        "  refine ⟨⟨_, h.1⟩, ?_⟩",
        "  intro x hx",
        "  simpa only [hl, hu] using h.2.2 x hx",
        "#print axioms exact_bounds",
        f"end {namespace}",
        "",
    ]
    source = "\n".join(lines)
    if len(source.encode("utf-8")) > MAX_SOURCE_BYTES:
        _error("literal outer-set receiving source exceeds its byte budget")
    return source, {
        "format": "Permansson.App.AffineOuterSetLeanCandidate.v2",
        "request_sha256": receipt["request_sha256"],
        "source_sha256": sha256(source.encode("utf-8")).hexdigest(),
        "declaration": namespace + ".exact_bounds",
        "module": MODULE,
        "compiler_status": "NOT_EXECUTED",
        "compatible_set_inclusion": "NOT_ESTABLISHED",
    }
