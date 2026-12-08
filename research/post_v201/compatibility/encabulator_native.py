"""Build optional Encabulator providers from pinned Git objects and run neutral exact checks."""

import argparse
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import os
import platform
import resource
import signal
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

from .authority import Observation
from .external_lp import reflect, standard_form
from .wire import ENCABULATOR, MAX_BYTES, load, native_bytes, rational, sha

HERE = Path(__file__).resolve().parent
V1 = "1b8d6de69ccd97002cb3cc40a3371183bd6850ec"
V2 = "488b503371d1d573824d6c4b9493afd468dec7fa"
VERIFIER_SOURCE = "76f77a384b1602635cb15a60dee2b01b0c82a7d7afbf4111f7d97f4fe2075394"
REGISTRY = {
    "closed": "4734797b430cff70c3afdaa909b995d2fff2060d1bdf0d8bda492e51fa21b811",
    "conditional": "070eb520e32bd5016e8922afbdd6fb72318427b17b046837296955916b3a7e3b",
}
DEFAULT_POLICY = {
    "closed": "e91144fe3d78b527135af6a86240f4c44422dd3be979e752dbdaa7f2f01720be",
    "conditional": "0436e5c566df091964be7e843a40d83230a0cc056c41bb2512d0531028bd0df5",
}


def enc(obj):
    return native_bytes(ENCABULATOR, obj)


class NativeFailure(ValueError):
    """A native rejection or resource failure. Never an arithmetic or LP value."""


def _run(command, cwd, data=b""):
    if len(data) > MAX_BYTES:
        raise ValueError("wire byte limit")
    env = {"PATH": os.defpath, "LANG": "C", "LC_ALL": "C"}

    limits = []
    for name, key, maximum in (
        ("cpu", resource.RLIMIT_CPU, 12),
        ("fsize", resource.RLIMIT_FSIZE, MAX_BYTES + 1),
        ("core", resource.RLIMIT_CORE, 0),
    ):
        inherited = [x for x in resource.getrlimit(key) if x != resource.RLIM_INFINITY]
        cap = min([maximum, *inherited])
        limits.append(f"--{name}={cap}:{cap}")
    with tempfile.TemporaryFile() as stdout, tempfile.TemporaryFile() as stderr:
        with subprocess.Popen(
            ["/usr/bin/prlimit", *limits, "--", *command],
            stdin=subprocess.PIPE,
            stdout=stdout,
            stderr=stderr,
            cwd=cwd,
            env=env,
            start_new_session=True,
        ) as process:
            try:
                process.communicate(data, timeout=15)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                raise NativeFailure("resource_limit: native wall time exceeded") from None
            stdout.seek(0)
            stderr.seek(0)
            out, err = stdout.read(MAX_BYTES + 1), stderr.read(MAX_BYTES + 1)
            if len(out) > MAX_BYTES or len(err) > MAX_BYTES:
                raise NativeFailure("resource_limit: native output exceeds wire limit")
            if process.returncode:
                raise NativeFailure((err or out).decode(errors="replace")[-750:])
            return out


def _snapshot(repository, oid, target):
    """Materialize tracked objects at the pin. Working files and build outputs are excluded."""
    target.mkdir()
    git = ["git", "--no-replace-objects", "-C", str(repository)]
    tree = subprocess.check_output(git + ["rev-parse", oid + "^{tree}"], text=True).strip()
    with tempfile.TemporaryFile() as archive:
        subprocess.run(git + ["archive", "--format=tar", oid], stdout=archive, check=True)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as files:
            if any(not (entry.isfile() or entry.isdir()) for entry in files.getmembers()):
                raise ValueError("unexpected special file in pinned provider")
            files.extractall(target, filter="data")
    return tree


@dataclass(frozen=True)
class Providers:
    work: Path
    matrix: Path
    verifier: Path
    node: Path
    provenance: dict

    def policy(self, kind):
        operation = {"closed": "policy", "conditional": "conditional-policy"}[kind]
        raw = _run([self.verifier, operation], self.work)
        if sha(raw) != DEFAULT_POLICY[kind]:
            raise ValueError("unexpected built-in native policy")
        return load(raw)

    def plan(self, operation, request):
        """Execute the pinned Node candidate generator. Replay remains separate."""
        if operation not in {"linear-program", "signed-gram", "certify-linear-program"}:
            raise ValueError("unselected planner")
        with tempfile.TemporaryDirectory(dir=self.work) as temp:
            path = Path(temp) / "input.json"
            path.write_bytes(enc(request))
            runtime = self.work / "v2/companions/proof-runtime"
            node = [self.node, "--max-old-space-size=128"]
            if operation == "certify-linear-program":
                return _run([*node, HERE / "native/certify.mjs", runtime, path], temp)
            return _run([*node, runtime / "cli.mjs", "plan", operation, path], temp)

    def _replay(self, kind, proof, goal, policy, *, registry=None):
        """SDK checks exact goal/policy/registry/source; a Fraction replay checks the same bytes."""
        if kind not in REGISTRY or any(
            type(d) is not bytes or len(d) > MAX_BYTES for d in (proof, goal, policy)
        ):
            raise ValueError("unselected verifier or invalid input")
        with tempfile.TemporaryDirectory(dir=self.work) as temp:
            p, g, lim, receipt = [Path(temp) / name for name in ("proof", "goal", "policy", "receipt")]
            for path, raw in ((p, proof), (g, goal), (lim, policy)):
                path.write_bytes(raw)
            src = self.work / "v2"
            raw = _run(
                [
                    sys.executable,
                    "-IB",
                    HERE / "native/sdk.py",
                    src / "companions/python-sdk/src",
                    self.verifier,
                    kind,
                    registry if registry is not None else REGISTRY[kind],
                    VERIFIER_SOURCE,
                    p,
                    g,
                    lim,
                ],
                temp,
            )
            receipt.write_bytes(raw)
            if kind == "conditional":
                cmd = [
                    src / "verification/check_conditional_proof.py",
                    p,
                    g,
                    lim,
                    "--native-receipt",
                    receipt,
                ]
            else:
                cmd = [src / "verification/check_proof_v1.py", p, g]
            reference = _run([sys.executable, "-EsB", *cmd], temp)
            result = load(raw)
            if kind == "closed" and load(reference) != load(goal):
                raise ValueError("independent reference goal differs")
            return result, raw, reference

    def replay(self, kind, proof, goal, policy):
        result, _, _ = self._replay(kind, proof, goal, policy)
        return result

    def observe_proof(self, kind, proof, goal, policy):
        """Obtain a fresh Observation suitable for the receiver's separate bind_receipt policy."""
        result, raw, reference = self._replay(kind, proof, goal, policy)
        indices = result.get("usedAntecedentIndices", [])
        used = {f"antecedent_{i}": enc(load(goal)["antecedents"][i]) for i in indices}
        environment = {
            "repository": "HMarcusWH/Riemann-Encabulator-2",
            **self.provenance["v2"],
            "toolchain": self.provenance["rust"],
            "closure_sha256": sha(enc(self.provenance)),
            "rule_registry_sha256": REGISTRY[kind],
            "verifier_sha256": self.provenance["verifier_sha256"],
            "resource_profile_sha256": sha(policy),
        }
        return Observation(
            mode="native_conditional" if used else "native_closed",
            goal=goal,
            subject=goal,
            evidence=proof,
            log=reference,
            result=raw,
            succeeded=True,
            used=used,
            environment=environment,
        )

    def lp(self, original, witness=None):
        mapped = standard_form(original)
        if witness is None:
            proof = self.plan("linear-program", mapped["problem"])
            steps = load(proof)["steps"]
            if [step["rule"] for step in steps] != ["linearProgramProblem", "linearProgramCertificate"]:
                raise ValueError("planner returned unselected LP rules")
            witness = steps[1]["witness"]
        else:
            proof = self.plan(
                "certify-linear-program", {"problem": mapped["problem"], "witness": witness}
            )
        reflected = reflect(original, mapped, witness)
        received = self.replay("closed", proof, enc(reflected["goal"]), enc(self.policy("closed")))
        return {"native": received, "mapped": mapped, "receiver": reflected}

    def product(self, profile, left, right):
        """Compare every returned row-major component with an independent exact product."""
        if profile not in {"i64", "i128", "i128-to-i64", "metered"}:
            raise ValueError("unknown arithmetic profile")

        def read_matrix(raw):
            if type(raw) is not list or not 1 <= len(raw) <= 24 or type(raw[0]) is not list:
                raise ValueError("matrix shape")
            width = len(raw[0])
            if not 1 <= width <= 24 or any(type(row) is not list or len(row) != width for row in raw):
                raise ValueError("matrix row shape")
            return [list(map(rational, row)) for row in raw]

        a, b = read_matrix(left), read_matrix(right)
        m, k, n = len(a), len(b), len(b[0])
        if len(a[0]) != k:
            raise ValueError("incompatible matrix dimensions")
        words = [profile, str(m), str(k), str(n)] + [
            x for rows in (left, right) for row in rows for x in row
        ]
        out = _run([self.matrix], self.work, " ".join(words).encode()).decode("ascii").split()
        expected = [
            str(sum((x * y for x, y in zip(row, col, strict=True)), Fraction()))
            for row in a
            for col in zip(*b, strict=True)
        ]
        if out != expected:
            raise ValueError("provider disagrees with independent matrix multiplication")
        return [out[i * n : (i + 1) * n] for i in range(m)]


@contextmanager
def prepare(v1, v2, build):
    """Compile a fresh private build from the two specified repositories and pinned locks."""
    build = Path(build).resolve()
    build.mkdir(parents=True, exist_ok=True)
    node_path = shutil.which("node")
    if not node_path:
        raise ValueError("Node 22+ required for the selected planner")
    node = Path(node_path).resolve()
    node_version = subprocess.check_output([node, "--version"], text=True).strip()
    rust_version = subprocess.check_output(["rustc", "--version"], text=True).strip()
    if int(node_version.lstrip("v").split(".")[0]) < 22 or not rust_version.startswith("rustc 1.85.1 "):
        raise ValueError("expected Node 22+ and the pinned Rust 1.85.1")
    rustc_info = subprocess.check_output(["rustc", "--version", "--verbose"], text=True)
    rust_sysroot = Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
    with tempfile.TemporaryDirectory(dir=build) as temporary:
        work = Path(temporary)
        tree1 = _snapshot(v1, V1, work / "v1")
        tree2 = _snapshot(v2, V2, work / "v2")
        driver = work / "driver"
        driver.mkdir()
        for name in ("Cargo.toml", "Cargo.lock", "matrix.rs"):
            shutil.copyfile(HERE / "native" / name, driver / name)
        target = work / "target"
        for manifest in (driver / "Cargo.toml", work / "v2/companions/proof-verifier/Cargo.toml"):
            subprocess.run(
                ["cargo", "build", "--locked", "--manifest-path", manifest, "--target-dir", target],
                cwd=work,
                check=True,
                timeout=300,
            )
        matrix = target / "debug/permansson-external-matrix"
        verifier = target / "debug/encabulator-proof-verifier"

        def digest(path):
            with path.open("rb") as stream:
                return hashlib.file_digest(stream, "sha256").hexdigest()

        provenance = {
            "v1": {"commit": V1, "tree": tree1},
            "v2": {"commit": V2, "tree": tree2},
            "rust": rust_version,
            "rustc_verbose": rustc_info,
            "rustc_sha256": digest(rust_sysroot / "bin/rustc"),
            "node": node_version,
            "node_sha256": digest(node),
            "python": sys.version,
            "python_sha256": digest(Path(sys.executable)),
            "platform": platform.platform(),
            "driver_sources": {
                name: digest(HERE / "native" / name)
                for name in ("sdk.py", "certify.mjs", "matrix.rs", "Cargo.toml")
            },
            "driver_sha256": digest(matrix),
            "verifier_sha256": digest(verifier),
            "driver_lock_sha256": digest(driver / "Cargo.lock"),
            "verifier_lock_sha256": digest(work / "v2/companions/proof-verifier/Cargo.lock"),
        }
        yield Providers(work, matrix, verifier, node, provenance)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["qualify"])
    for name in ("v1", "v2", "build"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    from .encabulator_qualification import qualify

    with prepare(args.v1, args.v2, args.build) as providers:
        print(json.dumps(qualify(providers), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
