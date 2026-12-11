"""Bind provider records to receiver-owned observations without creating authority.

This is the installed v2 form of the research authority contract. Observations
are supplied by a trusted receiver execution path, never parsed from a provider's
receipt. Binding does not execute, authenticate an observer, authorize release,
or certify empirical claims. Signed/hosted origin belongs to the separate
origin verifier. Explicit discharge evidence never rewrites the original mode.
"""
from __future__ import annotations

from copy import deepcopy
from dataclasses import dataclass

from ..errors import AppError
from ..versioning import sha40, sha256
from .typed_exchange_v2 import MAX_BYTES, PERMANSSON, digest, native_bytes

POLICY = "Permansson.App.ProviderExecutionPolicy.v2"
RECEIPT = "Permansson.App.ProviderExecution.v2"
DISCHARGE = "Permansson.App.PremiseDischarge.v2"
RECEIVER = "HMarcusWH/PermanssonLean"
FFBBP = "HMarcusWH/FFBBP"
REPOSITORIES = frozenset({
    RECEIVER, FFBBP, "HMarcusWH/zeta-23-lean",
    "HMarcusWH/Riemann-Encabulator", "HMarcusWH/Riemann-Encabulator-2",
})
EXECUTION_MODES = frozenset({
    "native_numeric", "native_closed", "native_conditional", "source_lean", "receiving_lean",
})
LEAN_MODES = frozenset({"source_lean", "receiving_lean"})
MODES = EXECUTION_MODES | {"evidence_reference", "unsupported"}
FOUNDATIONS = {
    RECEIVER: frozenset({"Classical.choice", "Quot.sound", "propext"}),
    FFBBP: frozenset(),
    "HMarcusWH/zeta-23-lean": frozenset({"Classical.choice", "Quot.sound", "propext"}),
}
UNSUPPORTED_REASONS = frozenset({
    "UNSUPPORTED_PROFILE", "UNSUPPORTED_TYPE", "UNSUPPORTED_PLATFORM",
    "UNQUALIFIED_PROVIDER", "MISSING_ENFORCEMENT", "UNAVAILABLE_SOURCE",
})
STATUSES = {
    "native_numeric": "NUMERIC_OBSERVATION_BOUND",
    "native_closed": "CLOSED_NATIVE_OBSERVATION_BOUND",
    "native_conditional": "CONDITIONAL_NATIVE_OBSERVATION_BOUND",
    "source_lean": "SOURCE_LEAN_OBSERVATION_BOUND",
    "receiving_lean": "RECEIVING_LEAN_OBSERVATION_BOUND",
    "evidence_reference": "REFERENCE_BYTES_MATCH",
    "unsupported": "UNSUPPORTED",
}
AUTHORITY = {
    "origin_authenticated": False,
    "hosted_run_authenticated": False,
    "independent_review": False,
    "release_authorized": False,
    "empirical_identification": False,
    "permission_to_execute": False,
    "scientific_claims_verified": False,
}


def require(condition, message):
    if not condition:
        raise AppError("PROVIDER_BINDING_V2", message)


def _exact(value, fields, label):
    require(type(value) is dict and set(value) == set(fields), "unexpected " + label + " fields")
    native_bytes(PERMANSSON, value)
    return value


def _text(value, label, maximum=256):
    require(type(value) is str and 0 < len(value) <= maximum, "invalid " + label)
    native_bytes(PERMANSSON, {"text": value})
    return value


def _names(value, label):
    require(type(value) is list and len(value) <= 64, "invalid " + label + " list")
    for item in value:
        _text(item, label)
    require(len(value) == len(set(value)), "duplicate " + label)
    return value


def _raw(value, label, *, empty=False):
    require(type(value) is bytes and len(value) <= MAX_BYTES and (empty or bool(value)),
            "expected actual bounded " + label + " bytes")
    return value


def environment(value):
    """The executable digest is separate from any version-output/log digest."""
    fields = {
        "repository", "commit", "tree", "toolchain", "closure_sha256",
        "executable_sha256", "verifier_sha256", "rule_registry_sha256", "resource_profile_sha256",
    }
    _exact(value, fields, "observed environment")
    require(type(value["repository"]) is str and value["repository"] in REPOSITORIES,
            "repository outside the selected inventory")
    for key in ("commit", "tree"):
        sha40(value[key], key)
    _text(value["toolchain"], "toolchain")
    for key in fields - {"repository", "commit", "tree", "toolchain"}:
        sha256(value[key], key)
    return deepcopy(value)


def _reference(value):
    _exact(value, {"repository", "commit", "tree", "path", "sha256"}, "evidence reference")
    require(type(value["repository"]) is str and value["repository"] in REPOSITORIES,
            "reference repository outside the selected inventory")
    sha40(value["commit"])
    sha40(value["tree"])
    sha256(value["sha256"])
    path = _text(value["path"], "reference path", 1024)
    require("\\" not in path and ":" not in path and "\x00" not in path
            and all(part not in ("", ".", "..") for part in path.split("/")),
            "reference path must be canonical and repository-relative")
    return deepcopy(value)


def validate_policy(value):
    require(type(value) is dict and type(value.get("mode")) is str and value["mode"] in MODES,
            "unsupported policy mode")
    mode = value["mode"]
    base = {"format", "mode", "capability", "goal_sha256", "subject_sha256"}
    if mode in EXECUTION_MODES:
        extra = {"environment", "antecedents", "result_sha256"}
        if mode in LEAN_MODES:
            extra |= {"expected_lean", "allowed_axioms"}
    else:
        extra = {"reference"} if mode == "evidence_reference" else {"reason"}
    _exact(value, base | extra, "receiver policy")
    require(value["format"] == POLICY, "unsupported receiver policy version")
    _text(value["capability"], "capability", 160)
    sha256(value["goal_sha256"])
    sha256(value["subject_sha256"])
    if mode in EXECUTION_MODES:
        env = environment(value["environment"])
        sha256(value["result_sha256"])
        antecedents = value["antecedents"]
        require(type(antecedents) is dict and len(antecedents) <= 64, "invalid antecedent inventory")
        for name, pin in antecedents.items():
            _text(name, "antecedent")
            sha256(pin)
        if mode in {"native_numeric", "native_closed"}:
            require(not antecedents, "unconditional native mode has antecedents")
        if mode == "native_conditional":
            require(bool(antecedents), "conditional native mode requires antecedents")
        if mode in LEAN_MODES:
            require(env["repository"] in FOUNDATIONS, "selected source has no Lean foundation policy")
            allowed = _names(value["allowed_axioms"], "allowed axiom")
            require(set(allowed).issubset(FOUNDATIONS[env["repository"]]),
                    "axiom allowance exceeds the selected foundation policy")
            if mode == "receiving_lean":
                require(env["repository"] == RECEIVER, "receiving Lean requires the receiver repository")
            lean = _exact(value["expected_lean"], {"declaration", "elaborated_type", "universes"},
                          "expected Lean subject")
            _text(lean["declaration"], "declaration")
            _text(lean["elaborated_type"], "fully elaborated type", 65_536)
            _names(lean["universes"], "universe")
    elif mode == "evidence_reference":
        _reference(value["reference"])
    else:
        require(type(value["reason"]) is str and value["reason"] in UNSUPPORTED_REASONS,
                "unknown unsupported reason")
    return deepcopy(value)


@dataclass(frozen=True)
class Observation:
    """Trusted receiver-side observation, never a provider-controlled wire parser."""
    mode: str
    goal: bytes
    subject: bytes
    result: bytes | None = None
    evidence: bytes | None = None
    log: bytes | None = None
    succeeded: bool | None = None
    environment: dict | None = None
    used: dict | None = None
    lean: dict | None = None
    reference: dict | None = None
    reason: str | None = None


def observed_receipt(policy, observation):
    """Derive hashes and classifications only from the independently held observation."""
    p = validate_policy(policy)
    require(type(observation) is Observation and observation.mode == p["mode"],
            "expected a receiver observation of the selected mode")
    o, mode = observation, p["mode"]
    goal = digest(_raw(o.goal, "goal"))
    subject = digest(_raw(o.subject, "subject"))
    require(goal == p["goal_sha256"] and subject == p["subject_sha256"],
            "observed goal or subject differs from the receiver request")
    out = {
        "format": RECEIPT, "mode": mode, "capability": p["capability"],
        "goal_sha256": goal, "subject_sha256": subject,
        "status": STATUSES[mode], "authority": dict(AUTHORITY),
    }
    if mode in EXECUTION_MODES:
        require(o.succeeded is True and o.reference is None and o.reason is None,
                "execution did not succeed or carries a nonexecution claim")
        actual_env = environment(o.environment)
        require(native_bytes(PERMANSSON, actual_env) == native_bytes(PERMANSSON, p["environment"]),
                "observed source, executable, closure or policy differs")
        result = digest(_raw(o.result, "result"))
        require(result == p["result_sha256"], "observed result differs from the receiver check")
        evidence = digest(_raw(o.evidence, "evidence"))
        log = digest(_raw(o.log, "log", empty=True))
        require(type(o.used) is dict and set(o.used) == set(p["antecedents"]),
                "used antecedents differ from the complete expected inventory")
        used = {}
        for name, raw in o.used.items():
            used[name] = digest(_raw(raw, "antecedent"))
            require(used[name] == p["antecedents"][name], "used antecedent bytes differ")
        out.update(environment=actual_env, result_sha256=result,
                   evidence_sha256=evidence, log_sha256=log, used=used)
        if mode in LEAN_MODES:
            lean = _exact(o.lean, {"declaration", "elaborated_type", "universes", "axioms"},
                          "observed Lean subject")
            expected = {key: lean[key] for key in ("declaration", "elaborated_type", "universes")}
            require(native_bytes(PERMANSSON, expected) == native_bytes(PERMANSSON, p["expected_lean"]),
                    "observed declaration, fully elaborated type or universes differ")
            axioms = _names(lean["axioms"], "observed axiom")
            require(set(axioms).issubset(p["allowed_axioms"]),
                    "observed axiom outside receiver policy")
            out["lean"] = {**deepcopy(expected), "axioms": sorted(axioms)}
        else:
            require(o.lean is None, "native mode cannot carry invented Lean observations")
    else:
        require(o.succeeded is None and o.environment is None and o.used is None
                and o.lean is None and o.result is None and o.log is None,
                "nonexecution mode cannot claim a computation or proof")
        if mode == "evidence_reference":
            reference = _reference(o.reference)
            require(o.reason is None and native_bytes(PERMANSSON, reference) ==
                    native_bytes(PERMANSSON, p["reference"]), "reference differs")
            evidence = digest(_raw(o.evidence, "referenced artifact"))
            require(evidence == reference["sha256"], "referenced artifact bytes differ")
            out.update(reference=reference, evidence_sha256=evidence)
        else:
            require(o.reference is None and o.evidence is None and o.reason == p["reason"],
                    "unsupported result carries evidence or a different reason")
            out["reason"] = o.reason
    native_bytes(PERMANSSON, out)
    return out


def bind_receipt(policy, observation, candidate):
    """Match a candidate to receiver observations; a self-consistent candidate is insufficient."""
    actual = observed_receipt(policy, observation)
    require(type(candidate) is dict and
            native_bytes(PERMANSSON, candidate) == native_bytes(PERMANSSON, actual),
            "candidate differs from independently observed bytes, mode, premises or authority")
    return actual


def receipt_identity(receipt):
    return digest(native_bytes(PERMANSSON, {
        "domain": "Permansson.App.BoundExecutionIdentity.v2", "receipt": receipt,
    }))


@dataclass(frozen=True)
class DischargeObservation:
    policy: dict
    observation: Observation
    candidate: dict


def bind_discharges(policy, observation, candidate, *, expected, discharges, claimed=None):
    """Check all used premises with separately bound, closed receiving observations.

    expected maps each premise name to a receiver-pinned proof-receipt identity.
    Every proof is rebound from its own actual observation and exact policy.
    The returned envelope keeps the original conditional mode unchanged.
    """
    base = bind_receipt(policy, observation, candidate)
    used = base.get("used")
    require(type(used) is dict and bool(used), "discharge requires actual used antecedents")
    require(type(expected) is dict and type(discharges) is dict and
            set(expected) == set(used) == set(discharges), "incomplete discharge inventory")
    records = {}
    for name in sorted(used):
        pin = sha256(expected[name])
        item = discharges[name]
        require(type(item) is DischargeObservation, "expected separately observed receiving proof")
        proof = bind_receipt(item.policy, item.observation, item.candidate)
        require(proof["mode"] == "receiving_lean" and not proof["used"]
                and proof["goal_sha256"] == used[name], "premise lacks its exact closed receiving proof")
        require(receipt_identity(proof) == pin, "receiving proof differs from receiver-pinned identity")
        records[name] = pin
    out = {
        "format": DISCHARGE, "original_mode": base["mode"],
        "receipt_sha256": receipt_identity(base), "used": dict(used),
        "discharged": records, "authority": dict(AUTHORITY),
    }
    if claimed is not None:
        require(type(claimed) is dict and native_bytes(PERMANSSON, claimed) == native_bytes(PERMANSSON, out),
                "discharge envelope differs from actual observations")
    return out
