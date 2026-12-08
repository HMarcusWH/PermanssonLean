"""Observe a pinned compiler on receiver-generated inputs in an isolated project build."""
from __future__ import annotations

import argparse
from contextlib import contextmanager
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))
from permansson_app.bundle import create_detached_manifest
from permansson_app.errors import AppError
from permansson_app.expert.nonfinite_contract import CAPABILITY, DECLARATION, MODULE, instance
from permansson_app.identity import canonical_bytes
from permansson_app.proof.evidence_consumer import TOOLCHAIN, _assess, audit_source
from permansson_app.strict_json import strict_read

from pr113_a2_successor_compiler_v2 import check_dependencies, parse_version, semantic_rejection


def git(root, *args):
    return subprocess.check_output(["git", "-C", root, *args], timeout=60)


def require_clean(root):
    if git(root, "status", "--porcelain=v1", "--untracked-files=all"):
        raise AppError("PROOF_SOURCE", "proof observation requires a clean checkout")
    return {k: git(root, "rev-parse", ref).decode().strip() for k, ref in
            (("source_commit", "HEAD"), ("source_tree", "HEAD^{tree}"))}


def dep_stamp(root, paths, modules, checkout, sysroot):
    """Fingerprint exactly the transitive modules elaboration imported, including Lean itself."""
    stamp = sha256(canonical_bytes(check_dependencies(root)))
    runtime = [sysroot / "bin/lean", sysroot / "bin/lake", *sorted((sysroot / "lib/lean").glob("*.so"))]
    for binary in runtime:
        if not binary.is_file() or not binary.resolve().is_relative_to(sysroot):
            raise AppError("PROOF_CLOSURE", "missing or foreign compiler runtime")
        with binary.open("rb") as stream:
            stamp.update(canonical_bytes([binary.relative_to(sysroot).as_posix(), file_digest(stream, "sha256").hexdigest()]))
    if (not 1 <= len(modules) <= 16384 or MODULE not in modules or len(modules) != len(set(modules))
            or any(not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", m) for m in modules)):
        raise AppError("PROOF_CLOSURE", "invalid compiler import inventory")
    expected_libraries = {
        "PermanssonResearch": checkout / ".lake/build/lib/lean", "PermanssonLean": checkout / ".lake/build/lib/lean",
        "Mathlib": (root / ".lake/packages/mathlib/.lake/build/lib/lean").resolve(),
        "Init": sysroot / "lib/lean", "Lean": sysroot / "lib/lean", "Std": sysroot / "lib/lean",
    }
    for module in sorted(modules):
        relative = Path(*module.split("."))
        providers = [path for path in paths if (path / relative).with_suffix(".olean").is_file()]
        if len(providers) != 1:
            raise AppError("PROOF_CLOSURE", "missing or shadowed compiled module " + module)
        library = providers[0].resolve()
        family = relative.parts[0]
        if family in expected_libraries and library != expected_libraries[family]:
            raise AppError("PROOF_CLOSURE", "wrong provider for " + module)
        base = library / relative
        if base.parent.resolve() != base.parent:
            raise AppError("PROOF_CLOSURE", "symlink in imported module path " + module)
        for suffix in (".olean", ".olean.server", ".olean.private", ".ir"):
            artifact = base.with_suffix(suffix)
            if artifact.is_symlink() or (artifact.exists() and not artifact.is_file()):
                raise AppError("PROOF_CLOSURE", "invalid compiled artifact for " + module)
            if artifact.is_file():
                with artifact.open("rb") as stream:
                    stamp.update(canonical_bytes([module, suffix, file_digest(stream, "sha256").hexdigest()]))
    return stamp.hexdigest()


@contextmanager
def observing(repo):
    repo = Path(repo).resolve(strict=True)
    before = require_clean(repo)
    commit = before["source_commit"]
    if git(repo, "show", commit + ":lean-toolchain").decode().strip() != TOOLCHAIN:
        raise AppError("PROOF_TOOLCHAIN", "unexpected source toolchain")
    env = {k: os.environ[k] for k in ("HOME", "PATH", "ELAN_HOME", "LANG", "LC_ALL") if k in os.environ}
    env.update(LAKE_NO_CACHE="1", NO_COLOR="1")
    check_dependencies(repo)
    with tempfile.TemporaryDirectory(prefix="permansson-proof-") as tmp:
        checkout = Path(tmp) / "project"
        checkout.mkdir()
        # Start from tracked bytes at the chosen Git object, with a fresh project olean directory.
        members = ["lakefile.toml", "lean-toolchain", "lake-manifest.json", "PermanssonLean",
                   "PermanssonLean.lean", "PermanssonResearch", "PermanssonResearch.lean"]
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["git", "-C", repo, "archive", commit, "--", *members],
                           stdout=archive, check=True, timeout=60)
            archive.seek(0)
            with tarfile.open(fileobj=archive) as tar:
                if any(not (item.isfile() or item.isdir()) for item in tar.getmembers()):
                    raise AppError("PROOF_SOURCE", "source archive contains a non-regular member")
                tar.extractall(checkout, filter="data")
        (checkout / ".lake").mkdir()
        (checkout / ".lake/packages").symlink_to((repo / ".lake/packages").resolve(), target_is_directory=True)

        def run(args, *, local_env=env, timeout=600, limit=4 * 1024 * 1024):
            # Keep diagnostics on disk, read at most the detached artifact's supported limit.
            with tempfile.TemporaryFile() as log:
                p = subprocess.run(args, cwd=checkout, env=local_env, stdout=log, stderr=subprocess.STDOUT,
                                   timeout=timeout, check=False)
                log.seek(0)
                raw = log.read(limit + 1)
                if len(raw) > limit:
                    raise AppError("PROOF_LIMIT", "compiler log exceeds limit")
                return p.returncode, raw

        def checked(args, **kwargs):
            code, log = run(args, **kwargs)
            if code:
                raise AppError("PROOF_COMPILER", log[-3000:].decode(errors="replace"))
            return log

        build = checked(["lake", "build", "+" + MODULE + ":olean"], timeout=2400)
        # Resolve the exact compiler and search path once. The driver's directory has no imports.
        def lake_value(*args):
            return subprocess.check_output(["lake", "env", *args], cwd=checkout, env=env,
                                           timeout=120).decode().strip()

        lean = Path(lake_value("lean", "--print-prefix")) / "bin/lean"
        paths = [Path(path) for path in lake_value("printenv", "LEAN_PATH").split(os.pathsep)]
        if not paths or any(not p.is_absolute() or not p.resolve().is_relative_to(checkout)
                            and not p.resolve().is_relative_to((repo / ".lake/packages").resolve())
                            and not p.resolve().is_relative_to(lean.parents[1]) for p in paths):
            raise AppError("PROOF_CLOSURE", "unexpected compiler module search path")
        driver_env = {**env, "LEAN_PATH": os.pathsep.join(map(str, paths))}
        version = checked([lean, "--version"], local_env=driver_env)
        parse_version(version.decode())
        inventory = checkout / "ProofClosureScan.lean"
        inventory.write_text(f"import {MODULE}\nrun_cmd\n  let env ← Lean.getEnv\n"
                             "  for name in env.header.moduleNames do\n    IO.println name\n", encoding="utf-8")
        modules = checked([lean, inventory.name], local_env=driver_env).decode().splitlines()
        dependencies = dep_stamp(repo, paths, modules, checkout, lean.parents[1].resolve())
        source = {**before, "toolchain": TOOLCHAIN,
                  "manifest_sha256": sha256((checkout / "lake-manifest.json").read_bytes()).hexdigest(),
                  "dependencies_sha256": dependencies, "compiler_sha256": sha256(version).hexdigest()}

        def observe(request, directory):
            model = instance(request)
            directory = Path(directory).resolve()
            if directory.is_relative_to(repo):
                raise AppError("PROOF_OUTPUT", "evidence output must be outside the source checkout")
            directory.mkdir(parents=True, exist_ok=False)
            files = {"Instance.lean": model.source.encode(), "Mutation.lean": model.mutant.encode(),
                     "Audit.lean": audit_source(model).encode(), "compiler.log": version, "build.log": build}
            for name, log in (("Instance.lean", "positive.log"), ("Audit.lean", "audit.log"),
                              ("Mutation.lean", "negative.log")):
                driver = checkout / name
                driver.write_bytes(files[name])
                code, raw = run([lean, driver.name], local_env=driver_env)
                if name == "Mutation.lean":
                    if not semantic_rejection(code, raw.decode(errors="replace")):
                        raise AppError("PROOF_MUTATION", "mutated statement unexpectedly elaborated")
                elif code:
                    raise AppError("PROOF_COMPILER", raw[-3000:].decode(errors="replace"))
                files[log] = raw
                if name == "Instance.lean":
                    compiler_exit = code
                elif name == "Audit.lean":
                    audit_exit = code
                else:
                    mutation_exit = code
            meta = {"format": "Permansson.App.ProofExecution.v1", "source": source,
                    "subject_sha256": model.subject_sha256, "theorem": model.theorem,
                    "declaration": DECLARATION, "compiler_exit": compiler_exit, "audit_exit": audit_exit,
                    "mutation_exit": mutation_exit}
            files["Execution.json"] = canonical_bytes(meta)
            assessment = _assess(files, request, source, provider="local-observed-compiler")
            if require_clean(repo) != before or dep_stamp(repo, paths, modules, checkout, lean.parents[1].resolve()) != dependencies:
                raise AppError("PROOF_SOURCE", "source or dependency closure changed during observation")
            for name, data in files.items():
                (directory / name).write_bytes(data)
            return {**assessment, "status": "LOCAL_PINNED_COMPILER", "origin_authenticated": False,
                    "source": source, "manifest": create_detached_manifest(directory, scope=CAPABILITY, **before)}

        yield observe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    request = strict_read(args.request)[1]
    with observing(ROOT) as observe:
        print(json.dumps(observe(request, args.output), sort_keys=True))


if __name__ == "__main__":
    main()
