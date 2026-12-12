"""Exact compiler-observed import and native theorem boundaries for v2 replay.

These pure checks never award execution. A live runner supplies the observed
inventory, then re-resolves every imported object in its closed search path.
Source import scanning may choose build order; it cannot establish this closure.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import re

from . import provider_replay as legacy


def compiler_identity(banner):
    match = re.fullmatch(r"Lean \(version (4\.(?:33\.0-rc2|34\.0|35\.0)), "
                         r"x86_64-unknown-linux-gnu, commit ([0-9a-f]{40}), Release\)", banner)
    legacy.require(match is not None, "compiler outside selected native versions")
    return match.groups()


def object_version(path, banner):
    """Check the selected Lean release's literal serialized-object header.

    Full-byte identities are checked separately. Header agreement alone does
    not make an object trusted or prove correspondence with source.
    """
    version, commit = compiler_identity(banner)
    path = legacy.plain(path)
    with path.open("rb") as handle:
        header = handle.read(80)
    legacy.require(len(header) == 80 and header[:5] == b"olean"
                   and header[7:40].split(b"\0", 1)[0] == version.encode()
                   and header[40:80] == commit.encode(),
                   "cross-version, malformed or wrong-build Lean object")
    return {"version": version, "compiler_commit": commit}


def loaded_closure(names, roots, own_prefixes, banner, *, expected=None, include_ir_signatures=False):
    """Resolve an actual compiler inventory with no ambient/shadow path fallback."""
    legacy.require(type(names) is list and 0 < len(names) <= 20000
                   and len(names) == len(set(names))
                   and all(type(n) is str and legacy.MODULE.fullmatch(n) for n in names),
                   "invalid compiler-observed module inventory")
    legacy.require(type(roots) is dict and roots and "sysroot" in roots,
                   "closed source and sysroot search paths required")
    frozen = {role: legacy.plain(path) for role, path in roots.items()}
    legacy.require(len({str(p) for p in frozen.values()}) == len(frozen)
                   and all(p.is_dir() for p in frozen.values()), "duplicate or missing import root")
    imports = legacy.objects(names, frozen, own_prefixes)
    # Lean 4.34 also maps .ir.sig files. Historical provider inventories
    # retain their original four-part format and exact recorded digests.
    if include_ir_signatures:
        for row in imports.values():
            path = (frozen[row["root"]] / row["path"]).with_suffix(".ir.sig")
            if path.exists() or path.is_symlink():
                row["files"][".ir.sig"] = legacy.sha(path)
    if expected is not None:
        legacy.require(imports == expected, "loaded object bytes differ from selected inventory")
    for row in imports.values():
        object_version((frozen[row["root"]] / row["path"]).with_suffix(".olean"), banner)
    return {"status": "OBJECT_BYTES_AND_VERSION_MATCHED_ONLY", "imports": imports,
            "imports_sha256": legacy.digest_json(imports), "native_execution_observed": False}


def exact_exports(rows, reference, *, strict=False, universes=None):
    """Match every selected native proposition, proof expression and axiom set."""
    legacy.require(type(rows) is list and len(rows) == len(reference) and bool(rows),
                   "missing or extra selected native theorem")
    normalized = []
    for row, expected in zip(rows, reference, strict=True):
        legacy.require(type(row) is dict, "invalid native theorem record")
        declaration = row.get("declaration", row.get("name"))
        typ = row.get("type", row.get("type_expression"))
        proof = row.get("proof", row.get("proof_value_expression"))
        axioms = row.get("axioms")
        legacy.require(declaration == expected["declaration"]
                       and type(typ) is str and 0 < len(typ) <= 8 * 1024 * 1024
                       and type(proof) is str and 0 < len(proof) <= 16 * 1024 * 1024,
                       "native declaration or complete expression missing")
        legacy.require(type(axioms) is list and all(type(a) is str for a in axioms)
                       and len(axioms) == len(set(axioms))
                       and sorted(axioms) == sorted(expected["axioms"])
                       and (not strict or not axioms), "native axiom policy differs")
        legacy.require(sha256(typ.encode()).hexdigest() == expected["type_sha256"]
                       and sha256(proof.encode()).hexdigest() == expected["proof_sha256"],
                       "native exact type or proof differs from historical selection")
        if universes is not None:
            legacy.require(row.get("universes") == universes[declaration],
                           "native universe context differs")
        if "consumer_axioms" in row:
            legacy.require(set(row["consumer_axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
                           and (not strict or not row["consumer_axioms"]), "consumer axiom policy differs")
        normalized.append({"declaration": declaration, "type_sha256": expected["type_sha256"],
                           "proof_sha256": expected["proof_sha256"], "axioms": sorted(axioms)})
    return normalized
