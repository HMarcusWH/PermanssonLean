"""Read-only validation of literal proof execution transcripts.

This is not a Lean runner. Transcript consistency is not a kernel check. The
receiver independently chooses the policy and may compare its own observed
bytes; signed evidence is handled by trust_policy_v2 using the existing origin
verifier. Provider code and artifact source text are never executed here.
"""
from __future__ import annotations

from dataclasses import dataclass
import re
from pathlib import PurePosixPath

from ..federation.typed_exchange_v2 import (EXECUTION as PROVIDER_FORMAT, bounded, exact, hash_bytes, load,
    names, require, text, validate_provider_execution)
from ..identity import canonical_bytes
from ..versioning import sha256 as digest
from .subject_binding_v2 import (ARTIFACTS, ENVIRONMENT_PINS, selection_digest, validate_policy)

FORMAT = "Permansson.App.ProofExecutionReceipt.v2"
MAX_ARTIFACT_BYTES = 4 * 1024 * 1024
MAX_TOTAL_BYTES = 32 * 1024 * 1024
FILES = ARTIFACTS | {"Execution.json"}


def json_object(raw):
    obj = load(raw)
    require(type(obj) is dict and canonical_bytes(bounded(obj)) == raw,
            "proof metadata must use exact canonical JSON")
    return obj


def same(a, b):
    return canonical_bytes(bounded(a)) == canonical_bytes(bounded(b))


def artifact_snapshot(bundle):
    require(type(bundle) is dict and set(bundle) == FILES, "incomplete or foreign execution artifacts")
    require(all(type(raw) is bytes and len(raw) <= MAX_ARTIFACT_BYTES for raw in bundle.values()) and
            sum(map(len, bundle.values())) <= MAX_TOTAL_BYTES, "execution artifact budget exceeded")
    return dict(bundle)


def relative_path(value):
    text(value, max_length=1024)
    require("\\" not in value and "\0" not in value and ":" not in value and not value.startswith("/") and
            all(part not in ("", ".", "..", ".git") for part in value.split("/")) and
            PurePosixPath(value).as_posix() == value, "invalid closure path")
    return value


def validate_closure(raw):
    obj = json_object(raw)
    exact(obj, ("format", "entries"), "compiler closure")
    require(obj["format"] == "Permansson.App.CompilerClosure.v2" and type(obj["entries"]) is list and
            0 < len(obj["entries"]) <= 4096, "invalid compiler closure inventory")
    modules, sources, objects = set(), set(), set()
    for row in obj["entries"]:
        exact(row, ("module", "source_path", "source_sha256", "object_path", "object_sha256"), "closure entry")
        module = text(row["module"], max_length=512)
        source, compiled = relative_path(row["source_path"]), relative_path(row["object_path"])
        require(module not in modules and source not in sources and compiled not in objects and
                source.endswith(".lean") and compiled.endswith(".olean"), "duplicate or mismatched compiler closure entry")
        modules.add(module)
        sources.add(source)
        objects.add(compiled)
        digest(row["source_sha256"])
        digest(row["object_sha256"])
    # The policy pins the closure bytes. Actual path/object observation is I04.
    return obj


def _negative(raw, selected):
    try:
        log = raw.decode("utf-8", "strict")
    except UnicodeError:
        require(False, "invalid mutation diagnostic encoding")
    line, term = selected["line"], re.escape(selected["term"])
    pattern = (rf"(?:[^\r\n]*[/\\])?Mutation\.lean:{line}:[1-9][0-9]*: error(?:\([^)]*\))?: Type mismatch\n"
               rf"[ \t]+{term}\nhas type\n(?P<actual>.+?)\nbut is expected to have type\n(?P<expected>.+?)\s*")
    match = re.fullmatch(pattern, log, re.DOTALL)
    require(match is not None and log.lower().count(": error") == 1,
            "negative control did not reject the selected proposition")
    actual = match.group("actual").strip()
    expected = match.group("expected").strip()
    require(hash_bytes(actual.encode()) == selected["actual_type_sha256"] and expected == selected["expected_type"],
            "negative control diagnostic changed its actual or expected type")


def _axioms(raw, declaration):
    try:
        log = raw.decode("utf-8", "strict")
    except UnicodeError:
        require(False, "invalid axiom diagnostic encoding")
    match = re.fullmatch(rf"'{re.escape(declaration)}' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])\s*", log)
    require(match is not None, "audit must name exactly the selected declaration")
    return names(match.group(1).split(", ") if match.group(1) else [])


def verify_transcript(policy, bundle):
    validate_policy(policy)
    bundle = artifact_snapshot(bundle)
    profile = policy["profile"]
    receipt = json_object(bundle["Execution.json"])
    exact(receipt, ("format", "selection_sha256", "execution", "context", "environment", "artifacts", "exit_codes"), "execution receipt")
    require(receipt["format"] == FORMAT and receipt["selection_sha256"] == selection_digest(policy),
            "execution is for a different receiver selection")
    require(same(receipt["context"], policy["context"]) and same(receipt["environment"], profile["environment"]),
            "source, attempt or compiler environment differs")
    actual = {name: hash_bytes(bundle[name]) for name in sorted(ARTIFACTS)}
    require(same(receipt["artifacts"], actual), "artifact bytes do not match receipt")
    for name, pin in policy["expected_files"].items():
        require(actual[name] == pin, "literal selected request/result/source differs: " + name)
    for name, field in ENVIRONMENT_PINS.items():
        require(actual[name] == profile["environment"][field], "literal build environment differs: " + name)
    validate_closure(bundle["Closure.json"])
    codes = exact(receipt["exit_codes"], ("build", "compile", "audit", "mutation"), "exit codes")
    require(all(type(v) is int for v in codes.values()) and codes == {"build":0,"compile":0,"audit":0,"mutation":1},
            "missing or unsuccessful execution controls")
    require(not bundle["positive.log"].strip() and bool(bundle["build.log"].strip()), "unexpected compiler output or missing build log")
    info = json_object(bundle["Type.json"])
    exact(info, ("declaration", "elaborated_type", "universes", "axioms", "used_antecedents"), "compiler export")
    expected = policy["expected_lean"]
    require(info["declaration"] == expected["declaration"] and type(info["elaborated_type"]) is str and
            hash_bytes(info["elaborated_type"].encode("utf-8")) == expected["type_sha256"] and
            same(info["universes"], expected["universes"]) and same(info["used_antecedents"], policy["used_antecedents"]),
            "elaborated proposition, universe context or antecedents differ")
    audit = _axioms(bundle["audit.log"], expected["declaration"])
    require(set(names(info["axioms"])) == set(audit), "compiler export and axiom audit disagree")
    _negative(bundle["negative.log"], policy["negative"])
    derived = {"format": PROVIDER_FORMAT, "mode": profile["mode"], "source": profile["source"],
               "subject_sha256": actual["Subject.json"], "goal_sha256": actual["Goal.txt"],
               "result_sha256": actual["Result.json"], "used_antecedents": policy["used_antecedents"],
               "discharged_antecedents": {}, "lean": {**expected, "axioms": sorted(audit)}}
    require(same(receipt["execution"], derived), "execution record differs from independently derived transcript")
    validate_provider_execution(derived, allowed_axioms=frozenset(profile["allowed_axioms"]))
    return {"status": "TRANSCRIPT_CONSISTENT_ONLY", "selection_sha256": receipt["selection_sha256"],
            "execution": derived, "context": dict(policy["context"]), "artifact_sha256": actual,
            "compiler_executable_sha256": profile["environment"]["compiler_executable_sha256"],
            "compiler_executable_verified_by_this_check": False,
            "origin_authenticated": False, "hosted_run_authenticated": False,
            "kernel_checked_proof": False, "permission_to_execute": False,
            "independent_acceptance": False, "release_authorized": False,
            "empirical_identification": False}


@dataclass(frozen=True)
class ReceiverObservation:
    """Receiver-controlled observation input; never construct from provider intake.

    This API compares independently acquired bytes; it cannot establish that the
    caller actually ran Lean, so the resulting status stays observational.
    """
    artifacts: dict
    measured_environment: dict
    measured_context: dict


def compare_receiver_observation(policy, candidate, observed):
    validate_policy(policy)
    require(policy["profile"]["origin"] == "local_observed" and policy["context"]["event"] == "local" and
            type(observed) is ReceiverObservation and observed.artifacts is not candidate,
            "separate local receiver observation required")
    require(same(observed.measured_environment, policy["profile"]["environment"]) and
            same(observed.measured_context, policy["context"]), "independent observation environment differs")
    # Equality of byte snapshots is not a provenance certificate.
    a, b = artifact_snapshot(candidate), artifact_snapshot(observed.artifacts)
    require(a == b, "candidate differs from independently obtained observation bytes")
    result = verify_transcript(policy, b)
    return {**result, "status": "RECEIVER_OBSERVATION_MATCHED_NOT_QUALIFIED"}
