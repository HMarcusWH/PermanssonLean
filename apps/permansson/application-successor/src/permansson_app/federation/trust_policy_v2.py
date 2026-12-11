"""Read-only v2 proof intake using the existing receiver-owned Ed25519 policy.

No new key registry is introduced. policy.json, request.json, nonce consumption,
expiry and revocation retain the existing origin verifier's semantics. The
additional subject and expectation files are receiver-controlled and checked
again before the origin verifier consumes the challenge.
"""
from pathlib import Path

from ..bundle import _read
from ..identity import canonical_bytes
from ..strict_json import strict_read
from ..proof.receiving_execution_v2 import FILES, REPOSITORY, assess, validate_expectation
from ..proof.subject_binding_v2 import digest, require, subject
from .origin import _read_verified

PURPOSE = "proof_execution_v2"
SUBJECT_FILE = "proof_subject.v2.json"
EXPECTATION_FILE = "proof_expectation.v2.json"


def verify_execution(receiver, root, manifest, envelope):
    receiver = Path(receiver)
    subject_bytes, descriptor = strict_read(receiver / SUBJECT_FILE)
    expected_bytes, expectation = strict_read(receiver / EXPECTATION_FILE, max_bytes=4 * 1024 * 1024)
    selected = subject(descriptor)
    frozen = validate_expectation(expectation, selected)

    def inspect(root, manifest, statement):
        scope = statement["scope"]
        source = frozen["source"]
        require(scope["repository"] == REPOSITORY and scope["capability"] == selected.profile
                and scope["subject_sha256"] == selected.subject_sha256
                and scope["source_commit"] == source["source_commit"]
                and scope["source_tree"] == source["source_tree"],
                "signed proof is outside the receiver-selected subject or source")
        snapshot = {}
        for entry in manifest["files"]:
            name = entry["path"]
            require(name in FILES, "unexpected proof artifact")
            raw = _read(Path(root), name)
            require(digest(raw) == entry["sha256"], "proof artifact changed during intake")
            snapshot[name] = raw
        checked = assess(snapshot, selected, frozen)
        require(strict_read(receiver / SUBJECT_FILE)[0] == subject_bytes
                and strict_read(receiver / EXPECTATION_FILE, max_bytes=4 * 1024 * 1024)[0] == expected_bytes,
                "receiver proof policy changed during intake")
        # A detached signature authenticates the selected signer's statement,
        # not GitHub's observation of a hosted run or independent mathematics.
        checked["status"] = "SIGNED_RECEIVING_EVIDENCE_MATCHED_REVIEW_REQUIRED"
        return checked

    return _read_verified(receiver, root, manifest, envelope, PURPOSE, inspect)
