"""Receiving-side audit of selected, actually emitted compiler inventories.

This module checks bytes and exact scope. A saved transcript alone is not evidence
that a compiler ran. The operator runner owns the execution and fresh output.
"""
from __future__ import annotations

from hashlib import sha256, file_digest
import json
from pathlib import Path
import re

MAX_JSON = 32 * 1024 * 1024
MAX_OBJECT = 128 * 1024 * 1024
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*\Z")
HEX = re.compile(r"[0-9a-f]{64}\Z")
SUFFIXES = (".olean", ".olean.server", ".olean.private", ".ir")
STANDARD = frozenset(("Classical.choice", "Quot.sound", "propext"))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def plain(path):
    path = Path(path).absolute()
    require(path == path.resolve(), "linked source or object path")
    return path


def hash_file(path, maximum=MAX_OBJECT):
    path = plain(path)
    require(path.is_file() and path.stat().st_size <= maximum, "missing or oversized artifact: " + str(path))
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def strict_json(raw):
    require(type(raw) in (str, bytes) and len(raw) <= MAX_JSON, "JSON evidence exceeds limit")
    def pairs(items):
        out = {}
        for k, v in items:
            require(k not in out, "duplicate JSON evidence key")
            out[k] = v
        return out
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=lambda x: (_ for _ in ()).throw(ValueError("nonfinite evidence")))


def read_json(path):
    path = plain(path)
    require(path.is_file() and path.stat().st_size <= MAX_JSON, "missing or oversized JSON artifact")
    return strict_json(path.read_bytes())


def module_names(names):
    require(type(names) is list and 0 < len(names) <= 20000 and
            all(type(n) is str and MODULE.fullmatch(n) for n in names), "invalid compiler module inventory")
    require(len(names) == len(set(names)), "duplicate imported module")
    return set(names)


def parse_inventory(raw):
    require(type(raw) is str and len(raw.encode()) <= MAX_JSON, "compiler log exceeds limit")
    rows = [line[len("XCOMP_MODULES "):] for line in raw.splitlines() if line.startswith("XCOMP_MODULES ")]
    require(len(rows) == 1, "missing or repeated compiler import inventory")
    names = strict_json(rows[0]); module_names(names)
    return names


def verify_objects(names, reported, roots, fresh_prefixes=(), fresh_roles=("fresh", "consumer")):
    """Independently resolve all loaded objects, reject ambiguity, compare each sidecar.

    Roots are receiver-selected, not taken from a foreign receipt. Exact compiler
    module names originate in the fresh probe or historical independent verifier.
    """
    names = module_names(names)
    require(type(reported) is dict and set(reported) == names, "incomplete imported object inventory")
    require(type(roots) is dict and 0 < len(roots) <= 128 and all(type(k) is str and k for k in roots), "invalid roots")
    roots = {k: plain(v) for k, v in roots.items()}
    require(all(p.is_dir() for p in roots.values()) and len(set(roots.values())) == len(roots), "missing or aliased object roots")
    for a in roots.values():
        require(not any(a != b and (a.is_relative_to(b) or b.is_relative_to(a)) for b in roots.values()), "overlapping object roots")
    results = {}
    for n in sorted(names):
        rel = Path(*n.split("."))
        matches = [(r, p / rel) for r, p in roots.items() if (p / rel).with_suffix(".olean").exists() or (p / rel).with_suffix(".olean").is_symlink()]
        require(len(matches) == 1, "missing or shadowed imported object: " + n)
        role, stem = matches[0]
        if n.startswith(fresh_prefixes):
            require(role in fresh_roles, "provider object is not from its fresh compilation root")
        files = {suffix: hash_file(stem.with_suffix(suffix)) for suffix in SUFFIXES
                 if stem.with_suffix(suffix).exists() or stem.with_suffix(suffix).is_symlink()}
        derived = {"root": role, "path": rel.as_posix(), "files": files}
        require(reported[n] == derived, "compiled object or root differs: " + n)
        results[n] = derived
    return results


def verify_exports(operation, rows, expected, allowed_axioms):
    """Compare literal type and proof digests and complete axiom inventory.

    The expected rows are independently pinned historical references. Proof hash
    equality is deliberately stronger than mere type equivalence; a changed proof
    requires a separately reviewed reference rather than automatic promotion.
    """
    allowed = frozenset(allowed_axioms)
    require(allowed <= STANDARD and (operation != "ffbbp" or not allowed), "invalid receiving axiom policy")
    require(type(rows) is list and type(expected) is list and len(rows) == len(expected) > 0, "incomplete proof exports")
    seen = set(); result = []
    for r, e in zip(rows, expected, strict=True):
        require(type(r) is dict and type(e) is dict, "invalid export record")
        name = r.get("declaration", r.get("name"))
        require(type(name) is str and name == e["declaration"] and name not in seen, "wrong/duplicate theorem export")
        seen.add(name)
        for k, ref_key in (("type", "type_sha256"), ("proof", "proof_sha256")):
            require(type(r.get(k)) is str and bool(r[k]) and HEX.fullmatch(e[ref_key]) and sha256(r[k].encode()).hexdigest() == e[ref_key], "proof or exact type changed: " + name)
        axioms = r.get("axioms")
        require(type(axioms) is list and all(type(x) is str for x in axioms) and len(axioms) == len(set(axioms)), "malformed axiom list")
        require(set(axioms) == set(e["axioms"]) and set(axioms) <= allowed, "axiom closure changed: " + name)
        universes = r.get("universes")
        if universes is None:
            require(operation == "opica" and "universes" not in e, "missing universe inventory")
        else:
            require(type(universes) is list and all(type(x) is str for x in universes) and len(universes) == len(set(universes)), "malformed universe inventory")
        if "universes" in e:
            require(universes == e["universes"], "universe context changed")
        result.append({"declaration": name, "type_sha256": e["type_sha256"], "proof_sha256": e["proof_sha256"], "axioms": sorted(axioms), "universes":universes})
    return result


def verify_command(directory, label, expected_executable=None):
    """Re-read command metadata and its two raw logs, not just stored digests."""
    require(type(label) is str and re.fullmatch(r"[A-Za-z0-9_.-]+", label) and label not in (".", ".."), "bad command label")
    directory = plain(directory)
    row = read_json(directory / (label + ".command.json"))
    require(type(row) is dict and set(row) == {"argv", "cwd", "status", "max_seconds", "stdout_sha256", "stderr_sha256"}, "invalid command record")
    require(type(row["status"]) is int and row["status"] == 0 and type(row["max_seconds"]) is int and row["max_seconds"] > 0, "missing successful command execution")
    require(type(row["argv"]) is list and row["argv"] and all(type(x) is str for x in row["argv"]), "missing command identity")
    if expected_executable is not None:
        require(row["argv"][0] == str(plain(expected_executable)), "wrong compiler executable in command")
    for stream in ("stdout", "stderr"):
        require(hash_file(directory / (label + "." + stream), MAX_JSON) == row[stream + "_sha256"], "raw command output changed")
    return row
