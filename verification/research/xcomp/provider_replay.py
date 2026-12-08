"""Isolated, local-only selected provider replay. Run with python -m and --help."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from research.post_v201.compatibility.census import inventory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MATRIX = ROOT / "research/post_v201/compatibility/toolchain_matrix.v1.json"
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
FF_IMPORT = re.compile(r"^import (FFBBP\.[\w.]+)$", re.M)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with plain(path).open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def plain(path):
    path = Path(os.path.abspath(path))
    require(path == path.resolve(), f"linked path: {path}")
    return path


def write(path, value):
    with path.open("x", encoding="utf-8") as handle:
        json.dump(value, handle, ensure_ascii=False, separators=(",", ":"), sort_keys=True)
        handle.write("\n")


def git(root, *args):
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(root), *args],
                                   env={"PATH": os.defpath, "LC_ALL": "C", "GIT_CONFIG_NOSYSTEM": "1",
                                        "GIT_CONFIG_GLOBAL": os.devnull}, timeout=120)


def clean(root):
    require(not git(root, "status", "--porcelain", "--untracked-files=all"), f"dirty checkout: {root}")
    require(all(x.startswith(b"H ") for x in git(root, "ls-files", "-v", "-z").split(b"\x00") if x),
            "hidden index entries are outside the replay profile")


def checkout(root, expected):
    require(git(root, "rev-parse", "HEAD").decode().strip() == expected["commit"], "wrong checkout commit")
    require(git(root, "rev-parse", "HEAD^{tree}").decode().strip() == expected["tree"], "wrong checkout tree")
    clean(root)


def package_paths(source, lock_hash):
    lockfile = source / "lake-manifest.json"
    require(sha(lockfile) == lock_hash, "wrong dependency lock")
    lock = json.loads(lockfile.read_bytes())
    require(lock["packagesDir"] == ".lake/packages", "unexpected package root")
    result = {}
    for pkg in lock["packages"]:
        name = pkg["name"]
        require(re.fullmatch(r"[A-Za-z0-9_-]+", name) and name not in result
                and pkg["type"] == "git" and not pkg.get("subDir"), "unsupported package")
        root = plain(source / ".lake/packages" / name)
        require(git(root, "rev-parse", "HEAD").decode().strip() == pkg["rev"], f"wrong package revision: {name}")
        clean(root)
        result[name] = plain(root / ".lake/build/lib/lean")
    return result


def invoke(args, cwd, env, out, label, timeout=300):
    """Preserve raw output and exit status, including partial output on failure."""
    so, se = out / (label + ".stdout"), out / (label + ".stderr")
    with so.open("xb") as stdout, se.open("xb") as stderr:
        proc = subprocess.run(args, cwd=cwd, env=env, stdout=stdout, stderr=stderr, timeout=timeout)
    write(out / (label + ".command.json"), {"argv": list(map(str, args)), "cwd": str(cwd),
          "status": proc.returncode, "max_seconds": timeout, "stdout_sha256": sha(so), "stderr_sha256": sha(se)})
    require(proc.returncode == 0, f"{label} exited {proc.returncode}. See {so} and {se}")
    return so


def toolchain(prefix, profile):
    for relative, digest in profile["linux_x86_64_binaries"].items():
        require(sha(prefix / relative) == digest, f"wrong toolchain binary: {relative}")


def modules(raw):
    entries = [line.removeprefix("XCOMP_MODULES ") for line in raw.splitlines() if line.startswith("XCOMP_MODULES ")]
    require(len(entries) == 1, "expected one compiler import inventory")
    names = json.loads(entries[0])
    require(isinstance(names, list) and 1 <= len(names) <= 20000 and len(set(names)) == len(names)
            and all(MODULE.fullmatch(n) for n in names), "invalid compiled module inventory")
    return names


def objects(names, roots, own_prefixes):
    """Resolve every module in Lean's actual import inventory inside the isolated path."""
    result = {}
    for name in sorted(names):
        rel = Path(*name.split("."))
        matches = [(role, base / rel) for role, base in roots.items() if (base / rel).with_suffix(".olean").is_file()]
        require(len(matches) == 1, f"missing or shadowed object: {name}")
        role, stem = matches[0]
        require(not name.startswith(own_prefixes) or role == "fresh", f"stale provider object: {name}")
        files = {suffix: sha(stem.with_suffix(suffix)) for suffix in (".olean", ".olean.server", ".olean.private", ".ir")
                 if stem.with_suffix(suffix).exists()}
        result[name] = {"root": role, "path": rel.as_posix(), "files": files}
    return result


def environment(prefix, out, packages):
    home = out / "home"
    home.mkdir()
    return {"HOME": str(home), "PATH": os.pathsep.join([str(prefix / "bin"), os.defpath]),
            "LEAN_SYSROOT": str(prefix), "LEAN_PATH": os.pathsep.join(map(str, packages.values())),
            "LC_ALL": "C.UTF-8", "LEAN_NUM_THREADS": "1", "GIT_NO_REPLACE_OBJECTS": "1", "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": os.devnull, "PYTHONDONTWRITEBYTECODE": "1"}


def check_ffbbp_export(raw, expected):
    rows = [json.loads(line.removeprefix("XCOMP_PROOF ")) for line in raw.splitlines()
            if line.startswith("XCOMP_PROOF ")]
    require(len(rows) == len(expected), "missing or duplicate compiler export")
    for row, spec in zip(rows, expected, strict=True):
        require(set(row) == {"declaration", "consumer", "type", "universes", "consumerType", "proof", "axioms"}
                and row["axioms"] == [] and row["universes"] == spec["universes"]
                and row["declaration"] == spec["declaration"] and row["consumer"] == spec["consumer"]
                and row["consumerType"] and row["proof"]
                and hashlib.sha256(row["type"].encode()).hexdigest() == spec["type_sha256"], "wrong proof export")
    return rows


def ffbbp(source, prefix, packages, out, env, profile):
    fresh = out / "objects"
    fresh.mkdir()
    roots = {"fresh": fresh, **packages, "sysroot": prefix / "lib/lean"}
    env = {**env, "LEAN_PATH": os.pathsep.join(map(str, roots.values()))}
    lean = prefix / "bin/lean"
    seen = {}

    def compile_module(name):
        if name in seen:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        source_file = plain(source / rel)
        data = git(source, "cat-file", "blob", "HEAD:" + rel.as_posix())
        require(source_file.read_bytes() == data, "source differs from pinned blob")
        for imported in FF_IMPORT.findall(data.decode()):
            compile_module(imported)
        obj = fresh / rel.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        invoke([lean, "-R", source, "-o", obj, source_file], source, env, out, name)
        seen[name] = hashlib.sha256(data).hexdigest()

    compile_module("FFBBP.Foundations.FiniteChannels")
    fixture = Path("PermanssonResearch/Compatibility/CountFixture.lean")
    fixture_obj = fresh / fixture.with_suffix(".olean")
    fixture_obj.parent.mkdir(parents=True)
    invoke([lean, "-R", ROOT, "-o", fixture_obj, ROOT / fixture], ROOT, env, out, "shared-input")
    require(sha(ROOT / fixture) == profile["input_sha256"], "wrong common count fixture")
    audit = out / "FFBBPCountAudit.lean"
    audit.write_bytes((HERE / "FFBBPCountAudit.lean.in").read_bytes())
    log = invoke([lean, "-R", out, "-o", out / "Audit.olean", audit], out, env, out, "audit")
    raw = log.read_text(encoding="utf-8")
    proofs = check_ffbbp_export(raw, profile["exports"])
    imports = objects(modules(raw), roots, ("FFBBP.", "PermanssonResearch."))
    require(set(seen) == {n for n in imports if n.startswith("FFBBP.")}, "source closure differs from actual imports")
    require("PermanssonResearch.Compatibility.CountFixture" in imports, "common count subject missing")
    external = {m: v for m, v in imports.items() if v["root"] != "fresh"}
    require(digest_json(external) == profile["external_objects_sha256"], "unrecognized dependency objects")
    return {"scope": "SELECTED_FFBBP_SOURCE_PROOFS", "source_modules": seen, "input_sha256": sha(ROOT / fixture), "imports": imports,
            "template_sha256": sha(audit), "audit_stdout_sha256": sha(log), "proofs": proofs}


def digest_json(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def opica(source, host, prefix, packages, out, env):
    # The pinned host owns both the independent expected-type consumers and the replay verifier.
    module = "research.RHRC.integration.opica_composition.provider"
    command = [sys.executable, "-I", "-B", "-X", f"pycache_prefix={out / 'pycache'}", "-c",
               "import runpy,sys;sys.path.insert(0,sys.argv.pop(1));"
               f"runpy.run_module('{module}',run_name='__main__')", host,
               "--provider-root", source, "--lake", prefix / "bin/lake", "--seconds-per-command", "600"]
    produce, verify = out / "produce", out / "verify"
    invoke([*command, "--output-dir", produce], out, env, out, "historical-produce", 7200)
    invoke([*command, "--output-dir", verify, "--verify", produce], out, env, out, "historical-verify", 7200)
    return opica_evidence(verify, prefix, packages)


def opica_evidence(verify, prefix, packages):
    """Inspect the native artifacts after the historical verifier succeeds."""
    receipt = json.loads((verify / "acceptance.json").read_bytes())
    require(receipt["source"]["commit"] == inventory()["ZP"]["commit"] and receipt["mode"] == "POLICY_ADAPTER_ONLY"
            and receipt["model_optimality"] == "NOT_ESTABLISHED" and receipt["RH"] == receipt["Step4"] == "OPEN",
            "historical provider result differs from selected policy")
    require(receipt["status"] == "ADMITTED_SELECTED_APIS_ONLY" and receipt["host_theorem_authority"] is False,
            "unexpected OPICA authority")
    report = json.loads((verify / "result.json").read_bytes())
    roots = {"fresh": verify / "objects", **packages, "sysroot": prefix / "lib/lean"}
    imported = objects(report["imported_objects"], roots, ("PermanssonLean.", "PermanssonResearch."))
    for module, item in imported.items():
        native_hashes = {suffix[1:]: digest for suffix, digest in item["files"].items() if suffix.startswith(".olean")}
        require(native_hashes == report["imported_objects"][module], "independently resolved OPICA object differs")
    return {"scope": "HISTORICAL_OPICA_POLICY_ADAPTER", "imports": imported, "receipt": receipt,
            "acceptance_sha256": sha(verify / "acceptance.json")}


def portable_linear(host, prefix, packages, out, env):
    fresh = out / "objects"
    fresh.mkdir()
    roots = {"fresh": fresh, **packages, "sysroot": prefix / "lib/lean"}
    env = {**env, "LEAN_PATH": os.pathsep.join(map(str, roots.values()))}
    names = ["EncabulatorLinearProgram", "EncabulatorLinearProgramBounds", "EncabulatorLinearSystem",
             "PortableLinearChecks"]
    for name in names:
        folder = "verification/formal" if name == "PortableLinearChecks" else "companions/proof-runtime/lean"
        rel = f"{folder}/{name}.lean"
        data = git(host, "cat-file", "blob", "HEAD:" + rel)
        require(plain(host / rel).read_bytes() == data, "wrong portable linear source")
        (fresh / f"{name}.lean").write_bytes(data)
        invoke([prefix / "bin/lean", "--trust=0", "-R", fresh, "-o", f"{name}.olean", f"{name}.lean"],
               fresh, env, out, name)
    probe = fresh / "PortableLinearAudit.lean"
    probe.write_bytes((HERE / "PortableLinearAudit.lean.in").read_bytes())
    log = invoke([prefix / "bin/lean", "--trust=0", "-R", fresh, "-o", "PortableLinearAudit.olean", probe],
                 fresh, env, out, "portable-audit")
    raw = log.read_text()
    exports = [json.loads(line.split(" ", 1)[1]) for line in raw.splitlines() if line.startswith("XCOMP_LINEAR ")]
    require([r["name"] for r in exports] == ["Encabulator.PortableLinear.optimal_sound",
            "Encabulator.PortableLinear.farkas_sound", "LinearAudit.exampleChecks"], "missing linear proofs")
    imports = objects(modules(raw), roots, ("Encabulator", "Portable"))
    require(all(n in imports for n in names), "incomplete portable linear closure")
    return {"scope": "PORTABLE_LINEAR_TYPED_PREDICATES", "imports": imports, "exports": exports,
            "template_sha256": sha(probe), "audit_stdout_sha256": sha(log)}


def gram(source, host, prefix, packages, out, env, node):
    """Execute both halves of the original signed Gram recipe; compare the independent consumer to its frozen goal."""
    require(node is not None, "node executable is required for the signed-Gram recipe")
    lean = prefix / "bin/lean"
    producer, checker = out / "producer", out / "checker"
    for name, argv in [("lean_adapter", [source, producer]), ("lean_signed_gram_checker", [producer, checker])]:
        script = host / "verification" / f"replay_{name}.mjs"
        invoke([node, script, *argv, lean], out, env, out, name, 7200)
    receipt_name = "lean_checker_refinement_receipt.json"
    expected = json.loads((host / "verification" / receipt_name).read_bytes())
    observed = json.loads((checker / receipt_name).read_bytes())
    # Platform is independently checked. The immutable reference recorded the Windows version banner.
    observed_version = observed.pop("compilerVersion")
    expected.pop("compilerVersion")
    require(observed == expected and observed_version == (out / "lean-version.stdout").read_text().strip(),
            "signed Gram exact receipt mismatch")
    for path, digest in [(checker / "EncabulatorConsumer.lean", expected["instance"]["consumerSourceSha256"]),
                         (checker / "EncabulatorExpected.lean", expected["instance"]["expectedSourceSha256"]),
                         (checker / "EncabulatorSignedGram.lean", expected["checker"]["sourceSha256"]),
                         (producer / "instances/signed-gram/proof.json", expected["instance"]["proofSha256"]),
                         (producer / "instances/signed-gram/goal.json", expected["instance"]["goalSha256"])]:
        require(sha(path) == digest, "signed-Gram evidence bytes differ from pinned receipt")
    probe = checker / "InspectConsumer.lean"
    probe.write_text("import Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n" + (checker / "EncabulatorConsumer.lean").read_text() +
                     "\n" + (HERE / "GramAudit.lean.in").read_text(), encoding="utf-8")
    roots = {"consumer": checker, "fresh": producer / "zeta", **packages, "sysroot": prefix / "lib/lean"}
    env = {**env, "LEAN_PATH": os.pathsep.join(map(str, roots.values()))}
    raw = invoke([lean, "--trust=0", "-R", checker, "-o", checker / "InspectConsumer.olean", probe],
                 checker, env, out, "gram-audit").read_text()
    imported = objects(modules(raw), roots, ("Zeta23.",))
    require("Zeta23.ExceptionalZero.ProbeGramNegativity" in imported and "EncabulatorSignedGram" in imported,
            "signed-Gram source or checker missing from elaborated imports")
    exports = [json.loads(line.split(" ", 1)[1]) for line in raw.splitlines() if line.startswith("XCOMP_GRAM ")]
    require([r["name"] for r in exports] == [expected["checker"]["soundness"], expected["instance"]["acceptance"],
                                             expected["instance"]["declaration"]], "missing Gram proof exports")
    return {"scope": "SELECTED_SIGNED_GRAM_COMPONENT", "receipt": observed, "imports": imported, "exports": exports,
            "audit_stdout_sha256": sha(out / "gram-audit.stdout"), "node_sha256": sha(node)}


def replay(kind, source, prefix, output, host=None, node=None):
    matrix = json.loads(MATRIX.read_bytes())
    profile = matrix["profiles"][matrix["operations"][kind]["environment"]]
    snapshots = inventory()
    source, prefix, output = map(plain, (source, prefix, output))
    source_pin = profile.get("source") or snapshots[profile["source_role"]]
    parties = [source, prefix, ROOT]
    if kind != "ffbbp":
        require(host is not None, "host checkout required")
        host = plain(host)
        require(host != source, "separate host and provider checkouts required")
        checkout(host, snapshots[profile["host_role"]])
        parties.append(host)
    require(all(not output.is_relative_to(root) for root in parties), "keep evidence outside source and toolchain")
    checkout(source, source_pin)
    require((source / "lean-toolchain").read_text().strip() == profile["toolchain"], "toolchain pin mismatch")
    packages = package_paths(source, profile["lock_sha256"])
    toolchain(prefix, profile)
    output.mkdir()
    env = environment(prefix, output, packages)
    lean = prefix / "bin/lean"
    version = invoke([lean, "--version"], output, env, output, "lean-version").read_text().strip()
    require(version == profile["linux_x86_64_version"], "wrong compiler identity")
    reported = invoke([lean, "--print-prefix"], output, env, output, "lean-prefix").read_text().strip()
    require(Path(reported) == prefix, "wrong compiler prefix")
    if kind == "ffbbp":
        evidence = ffbbp(source, prefix, packages, output, env, profile)
    elif kind == "opica":
        evidence = opica(source, host, prefix, packages, output, env)
    elif kind == "portable-linear":
        evidence = portable_linear(host, prefix, packages, output, env)
    elif kind == "signed-gram":
        evidence = gram(source, host, prefix, packages, output, env, node)
    else:
        raise ValueError("unknown native operation")
    external_pin = matrix["operations"][kind].get("external_objects_sha256")
    if external_pin:
        external = {m: v for m, v in evidence["imports"].items() if v["root"] not in {"fresh", "consumer"}}
        require(digest_json(external) == external_pin, "dependency object differs from independent reference")
    checkout(source, source_pin)
    if host:
        checkout(host, snapshots[profile["host_role"]])
    require(package_paths(source, profile["lock_sha256"]) == packages, "package environment changed")
    toolchain(prefix, profile)
    write(output / "result.json", {"schema": "Permansson.SelectedProviderReplay.v1", "operation": kind,
          "source_commit": source_pin["commit"], "source_tree": source_pin["tree"], "compiler": version,
          "policy_sha256": sha(MATRIX), "toolchain": profile["linux_x86_64_binaries"],
          "package_roots": {k: str(v) for k, v in packages.items()}, "evidence": evidence,
          "host_commit": snapshots[profile["host_role"]]["commit"] if host else None})


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("operation", choices=["ffbbp", "opica", "signed-gram", "portable-linear"])
    for name in ("source", "toolchain", "output", "host", "node"):
        cli.add_argument("--" + name, type=Path, required=name in ("source", "toolchain", "output"))
    args = cli.parse_args()
    try:
        node = args.node or shutil.which("node")
        replay(args.operation, args.source, args.toolchain, args.output, args.host, Path(node).resolve() if node else None)
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as err:
        cli.exit(1, f"NOT_ADMITTED {err}\n")
    print(args.output / "result.json")


if __name__ == "__main__":
    main()
