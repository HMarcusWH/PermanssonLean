"""Authenticate a detached, read-only candidate exchange with a receiver-owned Ed25519 key."""
from __future__ import annotations

import argparse
from contextlib import closing
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import tempfile
import time

from ..bundle import verify_detached_bundle
from ..errors import AppError
from ..identity import canonical_bytes
from ..strict_json import strict_read
from ..versioning import sha40, sha256 as digest


def exact(obj, names, label):
    if type(obj) is not dict or set(obj) != set(names.split()):
        raise AppError("ATTESTATION_SHAPE", "invalid " + label)
    return obj


def identifier(value):
    if type(value) is not str or not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]{0,119}", value):
        raise AppError("ATTESTATION_ID", "malformed identifier")
    return value


def scope(value):
    exact(value, "provider repository capability subject_sha256 source_commit source_tree", "request scope")
    identifier(value["provider"])
    identifier(value["capability"])
    if type(value["repository"]) is not str or not re.fullmatch(
        r"[A-Za-z0-9_.-]{1,80}/[A-Za-z0-9_.-]{1,100}", value["repository"]
    ):
        raise AppError("ATTESTATION_SCOPE", "invalid source repository")
    sha40(value["source_commit"])
    sha40(value["source_tree"])
    digest(value["subject_sha256"])
    return value


def verify_signature(raw_key, signature, statement):
    digest(raw_key, "Ed25519 public key")
    if type(signature) is not str or not re.fullmatch(r"[0-9a-f]{128}", signature):
        raise AppError("ATTESTATION_SIGNATURE", "malformed Ed25519 signature")
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        # RFC 8410 SubjectPublicKeyInfo for a raw 32-byte Ed25519 public key.
        key = directory / "public.der"
        key.write_bytes(bytes.fromhex("302a300506032b6570032100" + raw_key))
        sig = directory / "sig"
        sig.write_bytes(bytes.fromhex(signature))
        message = directory / "statement"
        message.write_bytes(canonical_bytes(statement))
        try:
            observed = subprocess.run(
                ["/usr/bin/openssl", "pkeyutl", "-verify", "-pubin", "-keyform", "DER",
                 "-inkey", str(key), "-rawin", "-in", str(message), "-sigfile", str(sig)],
                env={"OPENSSL_CONF": "/dev/null"}, stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL, timeout=5, check=False,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise AppError("ATTESTATION_VERIFIER", "Ed25519 verifier unavailable") from exc
        if observed.returncode:
            raise AppError("ATTESTATION_SIGNATURE", "signature verification failed")


def _valid_time(statement, key, policy, now):
    bounds = [statement["issued_at"], statement["expires_at"], key["valid_from"],
              key["valid_until"], policy["max_age_seconds"]]
    if any(type(v) is not int or v < 0 or v >= 2**53 for v in bounds):
        raise AppError("ATTESTATION_TIME", "invalid validity period")
    issued, expiry, start, end, lifetime = bounds
    if not (start <= issued <= now < expiry <= end and 0 < expiry - issued <= lifetime <= 86400):
        raise AppError("ATTESTATION_TIME", "attestation outside permitted lifetime")


def _consume_nonce(receiver, statement):
    database = receiver / "seen.sqlite3"
    if database.is_symlink():
        raise AppError("ATTESTATION_STATE", "receiver replay database must be a regular file")
    try:
        # Connection.__exit__ commits or rolls back; it does not close.
        # Exit the transaction first, then release the database handle on
        # both successful consumption and replay/error paths.
        with closing(sqlite3.connect(database, timeout=5)) as db, db:
            db.execute("CREATE TABLE IF NOT EXISTS seen (audience TEXT, nonce TEXT, "
                       "PRIMARY KEY(audience, nonce))")
            db.execute("INSERT INTO seen VALUES (?, ?)", (statement["audience"], statement["nonce"]))
    except sqlite3.IntegrityError as exc:
        raise AppError("ATTESTATION_REPLAY", "receiver already consumed this challenge") from exc
    except sqlite3.Error as exc:
        raise AppError("ATTESTATION_STATE", "receiver replay database unavailable") from exc


def _read_verified(receiver, root, manifest, envelope, purpose, inspect=None):
    """Run a fixed, receiver-selected inspector before committing the one-use challenge."""
    receiver = Path(receiver).resolve(strict=True)
    root = Path(root)
    real = root.resolve(strict=True)
    if receiver.is_relative_to(real) or real.is_relative_to(receiver):
        raise AppError("ATTESTATION_POLICY", "receiver state and artifact root must be separate")
    _, expected = strict_read(receiver / "request.json")
    exact(expected, "scope nonce", "receiver request")
    scope(expected["scope"])
    digest(expected["nonce"], "receiver challenge")
    _, policy = strict_read(receiver / "policy.json")
    exact(policy, "format audience keys max_age_seconds revoked_manifests", "receiver policy")
    if policy["format"] != "Permansson.App.OriginPolicy.v1":
        raise AppError("ATTESTATION_POLICY", "unsupported policy")
    identifier(policy["audience"])
    keys = policy["keys"]
    if type(keys) is not dict or not 1 <= len(keys) <= 128:
        raise AppError("ATTESTATION_POLICY", "bounded key registry required")
    revoked = policy["revoked_manifests"]
    if type(revoked) is not list or len(revoked) > 1024:
        raise AppError("ATTESTATION_POLICY", "invalid revocation registry")
    for entry in revoked:
        digest(entry)
    exact(envelope, "statement signature", "signed envelope")
    statement = exact(envelope["statement"], "format algorithm key_id purpose audience nonce issued_at "
                      "expires_at scope manifest_sha256", "signed statement")
    if (statement["format"] != "Permansson.App.DetachedAttestation.v1"
            or statement["algorithm"] != "Ed25519" or statement["purpose"] != purpose
            or statement["audience"] != policy["audience"]
            or statement["nonce"] != expected["nonce"] or scope(statement["scope"]) != expected["scope"]):
        raise AppError("ATTESTATION_BINDING", "receiver or requested subject differs")
    key = keys.get(identifier(statement["key_id"]))
    exact(key, "public_key provider repository capability purpose valid_from valid_until revoked", "trusted key")
    if (key["revoked"] is not False or key["purpose"] != purpose or
            any(key[k] != expected["scope"][k] for k in ("provider", "repository", "capability"))):
        raise AppError("ATTESTATION_KEY", "key revoked or outside authorized provider scope")
    _valid_time(statement, key, policy, int(time.time()))
    pin = digest(statement["manifest_sha256"])
    if pin in revoked:
        raise AppError("ATTESTATION_REVOKED", "artifact revoked by receiver")
    verify_signature(key["public_key"], envelope["signature"], statement)
    checked = verify_detached_bundle(root, manifest, expected_manifest_sha256=pin)
    s = expected["scope"]
    if (manifest["scope"] != s["capability"] or checked["declared_source"] !=
            {"source_commit": s["source_commit"], "source_tree": s["source_tree"]}):
        raise AppError("ATTESTATION_BINDING", "source or capability differs from signed request")
    result = inspect(root, manifest, statement) if inspect is not None else {}
    if strict_read(receiver / "policy.json")[1] != policy or strict_read(receiver / "request.json")[1] != expected:
        raise AppError("ATTESTATION_POLICY", "receiver policy or challenge changed during verification")
    _valid_time(statement, key, policy, int(time.time()))
    _consume_nonce(receiver, statement)
    return {"origin_authenticated": True, "key_id": statement["key_id"],
            "scope": s, "manifest_sha256": pin, "files_checked": checked["files_checked"],
            "permission_to_execute": False, "application_release_authorized": False,
            "independent_math_certification": False, "scientific_claims_verified": False, **result}


def verify_origin(receiver, root, manifest, envelope):
    return _read_verified(receiver, root, manifest, envelope, "detached_data")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("receiver", "bundle", "manifest", "envelope"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args(argv)
    try:
        print(json.dumps(verify_origin(args.receiver, args.bundle, strict_read(args.manifest)[1],
                                       strict_read(args.envelope)[1]), sort_keys=True))
        return 0
    except (AppError, OSError) as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    raise SystemExit(main())
