"""Signed detached proof intake using the existing receiver key/nonce store.

The origin verifier authenticates an envelope and consumes its one-use
challenge only after the fixed inspector succeeds. It does not certify Lean
execution, mathematical review or authorization. No artifact code is run.
"""
from __future__ import annotations

from pathlib import Path
from ..bundle import _read
from ..identity import canonical_bytes
from ..strict_json import strict_read
from .origin import _read_verified
from .typed_exchange_v2 import hash_bytes, require
from ..proof.subject_binding_v2 import expected_scope, validate_policy
from ..proof.receiving_execution_v2 import FILES, verify_transcript

PURPOSE = "proof_execution_v2"


def verify_signed_execution(receiver, root, manifest, envelope, policy):
    # Freeze the receiver-owned policy before consulting the supplied artifact.
    from json import loads
    validate_policy(policy)
    selected = loads(canonical_bytes(policy))
    require(selected["profile"]["origin"] == "signed_detached", "signed detached mode was not selected")
    scope = expected_scope(selected)
    receiver = Path(receiver)
    _, requested = strict_read(receiver / "request.json")
    require(type(requested) is dict and requested.get("scope") == scope, "receiver challenge is for another selected proof")

    def inspect(root, manifest, statement):
        require(statement["scope"] == scope, "signed scope differs from receiver selection")
        snapshot = {}
        for entry in manifest["files"]:
            name = entry["path"]
            require(name in FILES and name not in snapshot, "unexpected signed proof artifact")
            raw = _read(root, name)
            require(len(raw) == entry["size_bytes"] and hash_bytes(raw) == entry["sha256"],
                    "signed proof bytes changed during inspection")
            snapshot[name] = raw
        assessed = verify_transcript(selected, snapshot)
        # Do not let a nested consistency check overwrite the legacy origin result.
        assessed.pop("origin_authenticated")
        return {**assessed, "status": "SIGNED_TRANSCRIPT_MATCHED_REVIEW_REQUIRED"}

    return _read_verified(receiver, root, manifest, envelope, PURPOSE, inspect)
