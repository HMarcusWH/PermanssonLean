"""Verify signed execution bytes against a first-moment instance selected by the receiver."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from ..bundle import _read
from ..errors import AppError
from ..evidence import EvidenceSet, FORM, record_digest
from ..expert.nonfinite_contract import CAPABILITY, DECLARATION, instance
from ..federation.origin import _read_verified, exact
from ..identity import canonical_bytes
from ..replay import ReplayTarget, evaluate_replay
from ..strict_json import strict_loads, strict_read
from ..versioning import sha256 as digest

TOOLCHAIN = "leanprover/lean4:v4.34.0"
REPO = "HMarcusWH/PermanssonLean"
FILES = {"Execution.json", "Instance.lean", "Mutation.lean", "Audit.lean",
         "positive.log", "negative.log", "audit.log", "compiler.log", "build.log"}


def hash_bytes(raw):
    return sha256(raw).hexdigest()


def audit_source(model):
    # Ascribe an explicit receiver-generated type to the actual closed declaration.
    return (model.source + "\nopen MeasureTheory PermanssonResearch.Probability "
            "PermanssonResearch.Probability.FirstMomentAttainment\n"
            f"example : {model.theorem_type} := {DECLARATION}\n#print axioms {DECLARATION}\n")


def _axioms(log):
    name = re.escape(DECLARATION)
    match = re.fullmatch(rf"'({name})' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)\s*", log)
    if not match:
        raise AppError("PROOF_AUDIT", "invalid audit output for exact theorem")
    return match.group(2).split(", ") if match.group(2) else []


def _mutation(log, model):
    line = next(i for i, s in enumerate(model.mutant.splitlines(), 1) if s.startswith("  exact "))
    # Both Lean 4.34 formats (one-line and multiline diagnostic name).
    lines = log.splitlines()
    if (not lines or not re.fullmatch(rf"(?:[^\r\n]*[/\\])?Mutation\.lean:{line}:\d+: error(?:\([^)]*\))?: Type mismatch.*",
                                      lines[0], re.IGNORECASE)
            or not re.search(r"\nhas type\n.+\nbut is expected to have type\n\s+False\s*$", log, re.S)
            or model.theorem.rsplit(".", 1)[-1] not in log or log.lower().count(": error") != 1):
        raise AppError("PROOF_MUTATION", "negative control did not reject the changed conclusion")


def _assess(bundle, model_request, source, *, provider):
    """Inspect an immutable byte snapshot from the observing process or a verified envelope."""
    model = instance(model_request)
    if set(bundle) != FILES:
        raise AppError("PROOF_ARTIFACT", "incomplete or foreign proof artifact inventory")
    if (bundle["Instance.lean"] != model.source.encode() or bundle["Mutation.lean"] != model.mutant.encode()
            or bundle["Audit.lean"] != audit_source(model).encode()):
        raise AppError("PROOF_BINDING", "compiled source, theorem type or mutation differs from request")
    if bundle["positive.log"].strip() or not bundle["build.log"].strip():
        raise AppError("PROOF_LOG", "missing build output or unexpected compiler diagnostic")
    try:
        compiler = bundle["compiler.log"].decode("ascii").strip()
        axioms = _axioms(bundle["audit.log"].decode("utf-8"))
        _mutation(bundle["negative.log"].decode("utf-8"), model)
    except UnicodeError as exc:
        raise AppError("PROOF_LOG", "invalid compiler output encoding") from exc
    if not re.fullmatch(r"Lean \(version 4\.34\.0, [^,]+, commit [0-9a-f]{40}, Release\)", compiler):
        raise AppError("PROOF_TOOLCHAIN", "wrong Lean version or build")
    exact(source, "source_commit source_tree toolchain manifest_sha256 dependencies_sha256 "
          "compiler_sha256", "receiver build inputs")
    meta = strict_loads(bundle["Execution.json"])
    exact(meta, "format source subject_sha256 theorem declaration compiler_exit audit_exit mutation_exit",
          "proof execution")
    if (meta["format"] != "Permansson.App.ProofExecution.v1" or meta["source"] != source
            or meta["subject_sha256"] != model.subject_sha256 or meta["theorem"] != model.theorem
            or meta["declaration"] != DECLARATION or source["toolchain"] != TOOLCHAIN
            or source["compiler_sha256"] != hash_bytes(bundle["compiler.log"])):
        raise AppError("PROOF_BINDING", "execution identity or subject differs from receiver")
    for k in ("manifest_sha256", "dependencies_sha256", "compiler_sha256"):
        digest(source[k])
    codes = [meta[k] for k in ("compiler_exit", "audit_exit", "mutation_exit")]
    if any(type(v) is not int for v in codes) or codes != [0, 0, 1]:
        raise AppError("PROOF_EXIT", "incomplete or failed execution controls")
    raw_target = {"source_commit": source["source_commit"], "source_tree": source["source_tree"],
                  "toolchain": TOOLCHAIN, "declaration": DECLARATION, "subject_sha256": model.subject_sha256,
                  "emitted_sha256": hash_bytes(model.source.encode()),
                  "theorem_type_sha256": hash_bytes(model.theorem_type.encode())}
    target = ReplayTarget.parse(raw_target)
    transcript = {**raw_target, "format": "Permansson.App.LeanReplayTranscript.v1", "compiler_exit": 0,
                  "axiom_audit_exit": 0, "transitive_axioms": axioms, "compiler_evidence_id": "compile",
                  "audit_evidence_id": "audit", "negative_evidence_id": "mutation"}
    transcript_hash = hash_bytes(canonical_bytes(transcript))
    # These records are projections of the already authenticated/observed execution bytes.
    records = [{"format": FORM, "evidence_id": label, "kind": kind, "producer": provider, "reviewer": None,
                "status": "PASS", "source_commit": target.source_commit, "source_tree": target.source_tree,
                "subject_sha256": target.subject_sha256, "capability": CAPABILITY,
                "execution_profile": "isolated-real-dirac-first-moment.v1", "platform": "linux",
                "method_ids": [DECLARATION], "artifact_sha256": transcript_hash}
               for label, kind in (("compile", "lean_compiler"), ("audit", "axiom_audit"), ("mutation", "negative_mutation"))]
    evidence = EvidenceSet.from_external_hashes(records, trusted_expected_digests={
        r["evidence_id"]: record_digest(r) for r in records})
    checked = evaluate_replay(target, transcript, evidence)
    return {**checked, "status": "TRANSCRIPT_CONSISTENT_ONLY", "subject_sha256": target.subject_sha256, "theorem_type_sha256": target.theorem_type_sha256,
            "theorem": model.theorem, "transitive_axioms": axioms, "mode": "evidence_only",
            "numeric_evaluation": False, "hosted_run_authenticated": False}


def verify_execution(receiver, root, manifest, envelope):
    receiver = Path(receiver)
    _, request = strict_read(receiver / "model.json")
    model = instance(request)
    _, source = strict_read(receiver / "source.json")

    def inspect(root, manifest, statement):
        s = statement["scope"]
        if (s["repository"] != REPO or s["capability"] != CAPABILITY or s["subject_sha256"] != model.subject_sha256
                or (s["source_commit"], s["source_tree"]) != (source.get("source_commit"), source.get("source_tree"))):
            raise AppError("PROOF_SCOPE", "signed execution is outside the selected request")
        snapshot = {}
        for entry in manifest["files"]:
            name = entry["path"]
            if name not in FILES:
                raise AppError("PROOF_ARTIFACT", "unexpected execution artifact")
            raw = _read(root, name)
            if hash_bytes(raw) != entry["sha256"]:
                raise AppError("PROOF_ARTIFACT", "artifact changed during inspection")
            snapshot[name] = raw
        assessed = _assess(snapshot, request, source, provider=s["provider"])
        return {**assessed, "status": "SIGNED_COMPILER_EVIDENCE_MATCHED_REVIEW_REQUIRED"}

    if type(source) is not dict:
        raise AppError("PROOF_SCOPE", "receiver source policy required")
    return _read_verified(receiver, root, manifest, envelope, "proof_execution", inspect)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("receiver", "bundle", "manifest", "envelope"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args(argv)
    try:
        print(json.dumps(verify_execution(args.receiver, args.bundle, strict_read(args.manifest)[1],
                                           strict_read(args.envelope)[1]), sort_keys=True))
        return 0
    except (AppError, OSError) as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    raise SystemExit(main())
