"""Bind descriptions of externally obtained evidence to consumer-owned observations.

The observer and the policy come from the receiver. Loading another candidate
file as the observer does not establish provenance. This module compares records;
it does not execute providers, authenticate observers or approve releases.
"""

from dataclasses import dataclass
import re

from .wire import PERMANSSON, native_bytes, sha

MODES = {"native_numeric", "native_closed", "native_conditional", "source_lean", "receiving_lean"}
LEAN_MODES = {"source_lean", "receiving_lean"}
HEX = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
FFBBP = "HMarcusWH/FFBBP"
RECEIVER = "HMarcusWH/PermanssonLean"
PILOT_REPOSITORIES = {FFBBP, RECEIVER, "HMarcusWH/zeta-23-lean", "HMarcusWH/Riemann-Encabulator",
                      "HMarcusWH/Riemann-Encabulator-2"}


def _hash(value):
    if type(value) is not str or not HEX.fullmatch(value):
        raise ValueError("expected SHA-256")
    return value


def _strings(items):
    if type(items) is not list or any(type(k) is not str or not k for k in items):
        raise ValueError("expected list of names")
    if len(items) != len(set(items)):
        raise ValueError("duplicate name")
    return sorted(items)


@dataclass(frozen=True)
class Observation:
    """Results of independent replay, passed by a receiver-owned caller."""
    mode: str
    goal: bytes
    subject: bytes
    evidence: bytes
    log: bytes
    result: bytes
    succeeded: bool
    used: dict
    environment: dict
    lean: dict | None = None


def bind_receipt(policy, observation, candidate):
    """Return a classification only on exact agreement with independent replay."""
    required = {"mode", "goal_sha256", "subject_sha256", "result_sha256", "environment",
                "antecedents", "allowed_axioms", "expected_lean"}
    if type(policy) is not dict or set(policy) != required:
        raise ValueError("incomplete receiver policy")
    mode = observation.mode
    if mode not in MODES or mode != policy["mode"] or observation.succeeded is not True:
        raise ValueError("unexpected mode or unsuccessful replay")
    environment = observation.environment
    fields = {"repository", "commit", "tree", "toolchain", "closure_sha256", "verifier_sha256",
              "rule_registry_sha256", "resource_profile_sha256"}
    if type(environment) is not dict or set(environment) != fields or environment != policy["environment"]:
        raise ValueError("unexpected observation environment")
    if any(type(environment[k]) is not str or not COMMIT.fullmatch(environment[k]) for k in ("commit", "tree")):
        raise ValueError("expected exact source commit and tree")
    for k in ("closure_sha256", "verifier_sha256", "rule_registry_sha256", "resource_profile_sha256"):
        _hash(environment[k])
    if any(type(environment[k]) is not str or not environment[k] for k in ("toolchain", "repository")):
        raise ValueError("missing toolchain or source identity")
    if environment["repository"] not in PILOT_REPOSITORIES:
        raise ValueError("repository outside the canonical pilot inventory")
    actual = {"mode": mode, "environment": dict(environment)}
    for name in ("goal", "subject", "evidence", "log", "result"):
        value = getattr(observation, name)
        if type(value) is not bytes:
            raise ValueError("expected actual replay bytes")
        actual[name + "_sha256"] = sha(value)
    if any(actual[k] != policy[k] for k in ("goal_sha256", "subject_sha256", "result_sha256")):
        raise ValueError("independent replay differs from consumer request")
    expected_inputs = policy["antecedents"]
    used = observation.used
    if type(expected_inputs) is not dict or type(used) is not dict:
        raise ValueError("expected named premise inventory")
    for name, digest in expected_inputs.items():
        if type(name) is not str or not name:
            raise ValueError("empty premise identity")
        _hash(digest)
    for name, premise in used.items():
        if type(premise) is not bytes or sha(premise) != expected_inputs.get(name):
            raise ValueError("used unbound antecedent")
    if (mode in {"native_numeric", "native_closed"} and used) or (mode == "native_conditional" and not used):
        raise ValueError("proof mode contradicts replayed dependencies")
    actual["used"] = {name: sha(premise) for name, premise in used.items()}
    allowed = _strings(policy["allowed_axioms"])
    if mode in LEAN_MODES:
        info = observation.lean
        required = {"elaborated_type", "universes", "axioms"}
        if type(info) is not dict or set(info) != required:
            raise ValueError("expected elaborated Lean observation")
        _strings(info["universes"])
        if type(info["elaborated_type"]) is not str or not info["elaborated_type"]:
            raise ValueError("expected elaborated type")
        if policy["expected_lean"] != {k: info[k] for k in ("elaborated_type", "universes")}:
            raise ValueError("wrong elaborated type or universe context")
        axioms = _strings(info["axioms"])
        if not set(axioms).issubset(allowed):
            raise ValueError("axiom outside consumer policy")
        if environment["repository"] == FFBBP and (allowed or axioms):
            raise ValueError("FFBBP strict foundation requires empty dependencies")
        if mode == "receiving_lean" and environment["repository"] != RECEIVER:
            raise ValueError("receiving proof requires a local receiver observation")
        actual["lean"] = {**info, "axioms": axioms}
    elif policy["expected_lean"] is not None or allowed or observation.lean is not None:
        raise ValueError("native evidence cannot carry Lean observations")
    if type(candidate) is not dict or candidate != actual:
        raise ValueError("candidate receipt differs from independent observation")
    return actual


def receipt_identity(bound_receipt):
    return sha(native_bytes(PERMANSSON, {"domain": "Permansson.Research.BoundEvidence.v1",
                                         "receipt": bound_receipt}))


def check_discharges(bound_receipt, expected_discharges, observed_discharges):
    """Check identity of separately obtained receiving proof evidence for every used premise.

    Inputs are trusted receiver-side observations from bind_receipt, never raw
    candidate records. The native receipt keeps its original replay mode.
    """
    used = bound_receipt["used"]
    if set(expected_discharges) != set(used) or set(observed_discharges) != set(used):
        raise ValueError("incomplete or extraneous discharge inventory")
    for name, required in expected_discharges.items():
        proof = observed_discharges[name]
        if (proof["mode"] != "receiving_lean" or proof["used"] or proof["goal_sha256"] != used[name]
                or receipt_identity(proof) != _hash(required)):
            raise ValueError("premise lacks its exact receiving proof")
    return tuple(sorted(used))
