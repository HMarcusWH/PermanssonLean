"""Read-only proof-evidence assessment and explicit local receiving compilation.

Local replay compiles only fixed receiver-generated source in a pinned clean
checkout. Its resource profile is per-process limits with process-group cleanup,
not I05 aggregate-process qualification. It inventories direct imported objects;
a complete compiled-object/source correspondence is a separate I04 obligation.
Detached assessment never invokes this runner or executes artifact source.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
from hashlib import file_digest
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time
import uuid

from ..identity import canonical_bytes
from ..strict_json import strict_loads
from ..versioning import sha40, sha256
from .subject_binding_v2 import MAX_ARTIFACT, Subject, digest, records, require, semantic_rejection, subject

TOOLCHAIN = "leanprover/lean4:v4.34.0"
REPOSITORY = "HMarcusWH/PermanssonLean"
EXECUTION = "Permansson.App.ReceivingExecution.v2"
EXPECTATION = "Permansson.App.ReceivingExpectation.v2"
ENFORCEMENT = "local_per_process_limits_and_group_cleanup.v1"
FILES = frozenset({
    "Subject.json", "Instance.lean", "Mutation.lean", "Audit.lean", "Execution.json",
    "positive.log", "negative.log", "audit.log", "version.log", "dependencies.log",
    "dependencies.json", "objects.json",
})


def _exact(value, fields, label):
    require(type(value) is dict and set(value) == set(fields), "unexpected " + label + " fields")
    return value


def validate_source(value):
    _exact(value, {"repository", "source_commit", "source_tree", "toolchain",
                   "manifest_sha256", "dependencies_sha256", "direct_objects_sha256",
                   "compiler_executable_sha256", "compiler_version_sha256"}, "receiving source")
    require(value["repository"] == REPOSITORY and value["toolchain"] == TOOLCHAIN,
            "unregistered receiver source or compiler toolchain")
    sha40(value["source_commit"])
    sha40(value["source_tree"])
    for key in set(value) - {"repository", "source_commit", "source_tree", "toolchain"}:
        sha256(value[key], key)
    return deepcopy(value)


def validate_attempt(value, source):
    _exact(value, {"kind", "id", "run_id", "run_attempt", "job_id", "checkout_commit"}, "attempt")
    require(value["kind"] in ("local", "github_actions") and type(value["id"]) is str
            and re.fullmatch(r"[A-Za-z0-9_.-]{1,160}", value["id"]), "invalid observing attempt")
    require(type(value["run_attempt"]) is int and 1 <= value["run_attempt"] < 2**31,
            "invalid run attempt")
    require(value["checkout_commit"] == source["source_commit"], "attempt checkout differs")
    if value["kind"] == "local":
        require(value["run_id"] is None and value["job_id"] is None, "local attempt has hosted identifiers")
    else:
        require(all(type(value[key]) is int and 0 < value[key] < 2**53 for key in ("run_id", "job_id")),
                "hosted attempt needs explicit run and job identities")
    return deepcopy(value)


def expectation(selected, source, attempt, declarations):
    require(type(selected) is Subject, "receiver-generated subject required")
    require(type(declarations) is list and 0 < len(declarations) <= 256,
            "complete receiver kernel records required")
    source = validate_source(source)
    attempt = validate_attempt(attempt, source)
    # Reuse the audit parser to validate the complete declaration/type/axiom inventory.
    from .subject_binding_v2 import PREFIX
    raw = b"".join(PREFIX.encode() + canonical_bytes(row) + b"\n" for row in declarations)
    parsed = records(raw, selected)
    return {"format": EXPECTATION, "subject_sha256": selected.subject_sha256,
            "goal_sha256": selected.goal_sha256, "source": source, "attempt": attempt,
            "declarations": parsed}


def validate_expectation(value, selected):
    _exact(value, {"format", "subject_sha256", "goal_sha256", "source", "attempt", "declarations"},
           "receiver expectation")
    require(value["format"] == EXPECTATION and value["subject_sha256"] == selected.subject_sha256
            and value["goal_sha256"] == selected.goal_sha256, "receiver expected another proof subject")
    rebuilt = expectation(selected, value["source"], value["attempt"], value["declarations"])
    require(canonical_bytes(value) == canonical_bytes(rebuilt), "noncanonical receiver expectation")
    return rebuilt


def assess(bundle, selected, expected):
    """Match bytes to an independently selected expectation; no execution or authentication."""
    require(type(selected) is Subject and type(bundle) is dict and set(bundle) == FILES,
            "incomplete or foreign execution artifact inventory")
    for value in bundle.values():
        require(type(value) is bytes and len(value) <= MAX_ARTIFACT, "invalid or oversized artifact bytes")
    frozen = validate_expectation(expected, selected)
    for name, raw in (("Subject.json", selected.descriptor), ("Instance.lean", selected.source),
                      ("Mutation.lean", selected.mutation), ("Audit.lean", selected.audit)):
        require(bundle[name] == raw, "artifact differs from receiver-generated subject: " + name)
    meta = strict_loads(bundle["Execution.json"], max_bytes=MAX_ARTIFACT)
    _exact(meta, {"format", "subject_sha256", "goal_sha256", "source", "attempt",
                  "commands", "enforcement", "declarations_sha256"}, "execution metadata")
    require(meta["format"] == EXECUTION and meta["subject_sha256"] == selected.subject_sha256
            and meta["goal_sha256"] == selected.goal_sha256
            and canonical_bytes(meta["source"]) == canonical_bytes(frozen["source"])
            and canonical_bytes(meta["attempt"]) == canonical_bytes(frozen["attempt"]),
            "execution source, binary, subject or attempt differs from receiver")
    source = validate_source(meta["source"])
    require(meta["enforcement"] == ENFORCEMENT, "unqualified enforcement claim")
    version = bundle["version.log"]
    try:
        version_text = version.decode("ascii").strip()
    except UnicodeError as exc:
        raise ValueError("invalid compiler version output") from exc
    require(re.fullmatch(r"Lean \(version 4\.34\.0, [^,]+, commit [0-9a-f]{40}, Release\)",
                         version_text) is not None, "wrong receiving compiler release")
    require(digest(version) == source["compiler_version_sha256"],
            "compiler version-output bytes differ")
    require(digest(bundle["dependencies.json"]) == source["dependencies_sha256"]
            and digest(bundle["objects.json"]) == source["direct_objects_sha256"],
            "dependency snapshot differs from receiver")
    objects = strict_loads(bundle["objects.json"], max_bytes=MAX_ARTIFACT)
    require(type(objects) is dict and objects.get("scope") == "DIRECT_IMPORTS_ONLY",
            "direct object inventory cannot claim full closure")
    commands = _exact(meta["commands"], {"positive", "negative", "audit"}, "command inventory")
    for name, expected_exit in (("positive", 0), ("negative", 1), ("audit", 0)):
        row = _exact(commands[name], {"exit_code", "wall_ns", "log_sha256", "argv_sha256"}, "command")
        require(type(row["exit_code"]) is int and row["exit_code"] == expected_exit,
                "failed or incomplete compiler control")
        require(type(row["wall_ns"]) is int and 0 <= row["wall_ns"] <= 450_000_000_000,
                "invalid command duration")
        sha256(row["argv_sha256"])
        require(row["log_sha256"] == digest(bundle[name + ".log"]), "command log bytes differ")
    require(b": error" not in bundle["positive.log"] and b": error" not in bundle["audit.log"],
            "successful compiler transcript contains an error")
    mutation = semantic_rejection(commands["negative"]["exit_code"], bundle["negative.log"], selected)
    actual = records(bundle["audit.log"], selected)
    require(canonical_bytes(actual) == canonical_bytes(frozen["declarations"]),
            "compiled type, universe context or axioms differ from receiver expectation")
    require(meta["declarations_sha256"] == digest(canonical_bytes(actual)), "kernel record digest differs")
    return {
        "format": "Permansson.App.ReceivingEvidenceCheck.v2",
        "status": "TRANSCRIPT_CONSISTENT_ONLY", "mode": "receiving_lean",
        "profile": selected.profile, "subject_sha256": selected.subject_sha256,
        "goal_sha256": selected.goal_sha256, "source": source, "attempt": meta["attempt"],
        "declarations": actual, "mutation": mutation,
        "enforcement": ENFORCEMENT, "aggregate_enforcement_qualified": False,
        "compiled_object_source_correspondence": False, "hosted_run_authenticated": False,
        "permission_to_execute": False, "application_release_authorized": False,
        "independent_math_certification": False, "scientific_claims_verified": False,
    }


def _file_hash(path):
    with Path(path).open("rb") as handle:
        return file_digest(handle, "sha256").hexdigest()


def _git(repo, *args):
    result = subprocess.run(["/usr/bin/git", "-C", str(repo), *args], stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=30, check=False)
    require(result.returncode == 0 and len(result.stdout) <= MAX_ARTIFACT, "source Git inspection failed")
    return result.stdout


def _source_snapshot(repo, head, tree):
    require(_git(repo, "rev-parse", "HEAD").decode().strip() == head
            and _git(repo, "rev-parse", "HEAD^{tree}").decode().strip() == tree,
            "checkout differs from the exact selected commit and tree")
    require(not _git(repo, "status", "--porcelain=v1", "--untracked-files=all"),
            "receiving checkout is not clean")
    require((repo / "lean-toolchain").read_text().strip() == TOOLCHAIN, "wrong checked-out toolchain")
    manifest = (repo / "lake-manifest.json").read_bytes()
    data = strict_loads(manifest, max_bytes=MAX_ARTIFACT)
    require(data.get("packagesDir") == ".lake/packages" and type(data.get("packages")) is list
            and 0 < len(data["packages"]) <= 64, "unsupported dependency manifest")
    dependencies = {}
    paths = [repo / ".lake/build/lib/lean"]
    for entry in data["packages"]:
        name, revision = entry.get("name"), entry.get("rev")
        require(entry.get("type") == "git" and type(name) is str
                and re.fullmatch(r"[A-Za-z0-9_-]{1,80}", name) and name not in dependencies,
                "non-pinned or duplicate dependency")
        sha40(revision)
        root = (repo / ".lake/packages" / name).resolve(strict=True)
        require(root.is_relative_to((repo / ".lake/packages").resolve()), "dependency escapes its source root")
        require(_git(root, "rev-parse", "HEAD").decode().strip() == revision
                and not _git(root, "status", "--porcelain=v1", "--untracked-files=all"),
                "dependency source differs from its manifest pin")
        dependencies[name] = {"commit": revision, "tree": _git(root, "rev-parse", "HEAD^{tree}").decode().strip()}
        paths.append(root / ".lake/build/lib/lean")
    require(all(path.is_dir() for path in paths), "prebuilt dependency objects are unavailable")
    return manifest, canonical_bytes(dependencies), tuple(path.resolve(strict=True) for path in paths)


def _control_args(role, source):
    # Elaborate all three controls synchronously to bound worker stacks.
    # Lean uses -M4500 internally. The OS caps remain 8 GiB of address
    # space, 450 CPU seconds and 4 MiB per file in _command.
    return ["-j1", "-M4500", "-DElab.async=false", str(source)]


def _command(compiler, args, cwd, env, log, *, timeout=450):
    """Pinned compiler only; requested limits are per-process, not aggregate."""
    # Lean 4.34 reserves 1 GiB per worker stack on this target. Bind the
    # smaller stack in the recorded argv so imports fit the same 8 GiB limit.
    if "-j1" in args:
        args = ["-s65536", *args]
    launcher = (
        "import ctypes,os,sys;"
        "libc=ctypes.CDLL(None);"
        "os._exit(125) if libc.prctl(1,9,0,0,0) or os.getppid()!=int(sys.argv[1]) else None;"
        "os.execve(sys.argv[2],sys.argv[2:],os.environ)"
    )
    command = ["/usr/bin/prlimit", "--cpu=450:450", "--as=8589934592:8589934592",
               "--fsize=" + str(MAX_ARTIFACT) + ":" + str(MAX_ARTIFACT), "--core=0:0", "--",
               sys.executable, "-I", "-S", "-c", launcher, str(os.getpid()), str(compiler), *args]
    start = time.monotonic_ns()
    with log.open("xb") as stream:
        process = subprocess.Popen(command, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                                   stdout=stream, stderr=subprocess.STDOUT, start_new_session=True,
                                   close_fds=True)
        try:
            code = process.wait(timeout=timeout)
        except BaseException:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            raise
        finally:
            # A successful leader can leave a child behind. Clean up the whole
            # original process group on every path; detached groups remain
            # outside this explicitly narrower per-process profile.
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
    raw = log.read_bytes()
    require(len(raw) <= MAX_ARTIFACT, "compiler output exceeds profile")
    return {"exit_code": code, "wall_ns": time.monotonic_ns() - start,
            "log_sha256": digest(raw), "argv_sha256": digest(canonical_bytes([str(compiler), *args]))}


def _objects(raw, paths, compiler_lib):
    try:
        lines = raw.decode("utf-8").splitlines()
    except UnicodeError as exc:
        raise ValueError("invalid compiler dependency output") from exc
    require(bool(lines) and len(lines) <= 1024, "invalid direct import inventory")
    values, seen = [], set()
    compiler_lib = compiler_lib.resolve(strict=True)
    allowed = (*paths, compiler_lib)
    # Lean 4.34 --deps emits the implicit Init twice even with no imports.
    # Keep the raw log. Count this exact prelude prefix once, then validate
    # and hash it along with every explicit import, rejecting other repeats.
    init = compiler_lib / "Init.olean"
    if lines[:2] == [str(init), str(init)] and not init.is_symlink():
        lines = lines[1:]
    for line in lines:
        candidate = Path(line)
        path = (candidate if candidate.is_absolute() else paths[0].parents[3] / candidate).resolve(strict=True)
        require(path.suffix == ".olean" and path.is_file()
                and any(path.is_relative_to(root) for root in allowed), "ambient or invalid imported object")
        require(str(path) not in seen, "duplicate direct imported object")
        seen.add(str(path))
        values.append({"resolved_path": str(path), "sha256": _file_hash(path)})
    return canonical_bytes({"scope": "DIRECT_IMPORTS_ONLY", "objects": values})


def _publish_directory(stage, output):
    """Linux atomic publication without replacing a concurrently created directory."""
    import ctypes
    libc = ctypes.CDLL(None, use_errno=True)
    rename = getattr(libc, "renameat2", None)
    require(rename is not None, "atomic no-replace directory publication unavailable")
    rename.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint]
    rename.restype = ctypes.c_int
    if rename(-100, os.fsencode(stage), -100, os.fsencode(output), 1):
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error), str(output))


def run_local(descriptor, repo, compiler, output, *, head, tree, compiler_sha256):
    """Execute fresh fixed receiving sources. Requires already built, clean sources.

    output must be new and outside repo. This local event does not authenticate
    a hosted run or establish aggregate provider containment / full object closure.
    """
    require(sys.platform == "linux", "local replay profile requires Linux")
    sha40(head)
    sha40(tree)
    sha256(compiler_sha256)
    repo, compiler = Path(repo).resolve(strict=True), Path(compiler).resolve(strict=True)
    output = Path(output).parent.resolve(strict=True) / Path(output).name
    require(not output.exists() and not output.is_relative_to(repo), "output must be new and outside source")
    require(compiler.name == "lean" and compiler.is_file() and os.access(compiler, os.X_OK)
            and _file_hash(compiler) == compiler_sha256, "compiler executable differs from receiver pin")
    selected = subject(descriptor)
    manifest, dependencies, paths = _source_snapshot(repo, head, tree)
    compiler_lib = compiler.parent.parent / "lib/lean"
    require(compiler_lib.is_dir(), "compiler library path is unavailable")
    env = {"PATH": str(compiler.parent) + ":/usr/bin:/bin", "LANG": "C.UTF-8",
           "LEAN_PATH": os.pathsep.join(map(str, paths))}
    attempt = {"kind": "local", "id": uuid.uuid4().hex, "run_id": None, "run_attempt": 1,
               "job_id": None, "checkout_commit": head}
    with tempfile.TemporaryDirectory(dir=repo / ".lake", prefix="receiving-v2-") as work:
        folder = Path(work)
        artifacts = {"Subject.json": selected.descriptor, "Instance.lean": selected.source,
                     "Mutation.lean": selected.mutation, "Audit.lean": selected.audit,
                     "dependencies.json": dependencies}
        for name, raw in artifacts.items():
            (folder / name).write_bytes(raw)
        version = _command(compiler, ["--version"], repo, env, folder / "version.log", timeout=30)
        require(version["exit_code"] == 0, "compiler version probe failed")
        deps = _command(compiler, ["--deps", str(folder / "Audit.lean")], repo, env,
                        folder / "dependencies.log", timeout=60)
        require(deps["exit_code"] == 0, "compiler import inspection failed")
        object_bytes = _objects((folder / "dependencies.log").read_bytes(), paths, compiler_lib)
        (folder / "objects.json").write_bytes(object_bytes)
        commands = {}
        for role, filename in (("positive", "Instance.lean"), ("audit", "Audit.lean"), ("negative", "Mutation.lean")):
            commands[role] = _command(compiler, _control_args(role, folder / filename),
                                      repo, env, folder / (role + ".log"))
            require(commands[role]["exit_code"] == (1 if role == "negative" else 0),
                    role + " compiler control failed; no proof receipt was published")
        source = {
            "repository": REPOSITORY, "source_commit": head, "source_tree": tree, "toolchain": TOOLCHAIN,
            "manifest_sha256": digest(manifest), "dependencies_sha256": digest(dependencies),
            "direct_objects_sha256": digest(object_bytes), "compiler_executable_sha256": compiler_sha256,
            "compiler_version_sha256": digest((folder / "version.log").read_bytes()),
        }
        types = records((folder / "audit.log").read_bytes(), selected)
        expected = expectation(selected, source, attempt, types)
        meta = {"format": EXECUTION, "subject_sha256": selected.subject_sha256,
                "goal_sha256": selected.goal_sha256, "source": source, "attempt": attempt,
                "commands": commands, "enforcement": ENFORCEMENT,
                "declarations_sha256": digest(canonical_bytes(types))}
        (folder / "Execution.json").write_bytes(canonical_bytes(meta))
        bundle = {name: (folder / name).read_bytes() for name in FILES}
        report = assess(bundle, selected, expected)
        require(_source_snapshot(repo, head, tree) == (manifest, dependencies, paths)
                and _file_hash(compiler) == compiler_sha256
                and _objects(bundle["dependencies.log"], paths, compiler_lib) == object_bytes,
                "source, dependency or compiler bytes changed during replay")
        report.update(status="LOCAL_COMPILER_OBSERVED_REVIEW_REQUIRED", origin_authenticated=False)
        # Complete inspection precedes publication. The output parent is receiver-owned.
        import shutil
        stage = Path(tempfile.mkdtemp(dir=output.parent, prefix=".receiving-v2-stage-"))
        try:
            (stage / "bundle").mkdir()
            for name, raw in bundle.items():
                (stage / "bundle" / name).write_bytes(raw)
            (stage / "expectation.json").write_bytes(canonical_bytes(expected))
            (stage / "report.json").write_bytes(canonical_bytes(report))
            require(not output.exists(), "receiving output appeared during execution")
            _publish_directory(stage, output)
        except BaseException:
            shutil.rmtree(stage, ignore_errors=True)
            raise
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("subject", type=Path)
    parser.add_argument("repo", type=Path)
    parser.add_argument("compiler", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--head", required=True)
    parser.add_argument("--tree", required=True)
    parser.add_argument("--compiler-sha256", required=True)
    args = parser.parse_args()
    descriptor = strict_loads(args.subject.read_bytes())
    print(json.dumps(run_local(descriptor, args.repo, args.compiler, args.output, head=args.head,
                               tree=args.tree, compiler_sha256=args.compiler_sha256), sort_keys=True))


if __name__ == "__main__":
    main()
