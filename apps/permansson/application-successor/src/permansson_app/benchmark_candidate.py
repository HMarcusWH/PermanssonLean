"""Run or independently recheck a fixed X1 or bounded AE-01 checkout candidate.

python -m permansson_app.benchmark_candidate REQUEST OUTPUT --checkout CHECKOUT
Pass --verify RECEIPT to reconstruct and compare a previously generated receipt.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from .benchmark_sources import PINNED
from .budget import limits_from_env
from .errors import AppError
from .identity import canonical_bytes
from .single_worker import bounded_worker, single_worker
from .strict_json import MAX_BYTES, strict_loads

CERTIFICATE = "research/paper_closures/spec/certificates/x1_exact_tables.json"
RECEIPT_LIMIT = 1024 * 1024
X1_REQUEST = {"format": "Permansson.Research.FixedBenchmark.v1", "kind": "x1"}
FORMAT = "Permansson.App.BenchmarkCandidate.v1"


def read_file(path, limit):
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise ValueError("expected an ordinary file")
        data = stream.read(limit + 1)
        if len(data) > limit:
            raise ValueError("file exceeds candidate budget")
        return data


def snapshot(checkout, tmp, kind):
    selected = {}
    for name, digest in PINNED.items():
        if ("approx_equilibrium/" in name) == (kind == "x1"):
            continue
        data = read_file(checkout / name, 1024 * 1024)
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"source differs from the fixed candidate dependency: {name}")
        # Only verified bytes enter the import path. The caller's checkout never does.
        dest = tmp / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        selected[name] = digest
    return selected


def compute(request, checkout, private):
    raw = strict_loads(request)
    if not isinstance(raw, dict):
        raise ValueError("request must be an object")
    kind = raw.get("kind")
    if kind not in ("x1", "regret", "kite", "discounted", "transport"):
        raise ValueError("unsupported benchmark")
    selected = snapshot(checkout, private, kind)
    sys.path.insert(0, str(private))
    if kind == "x1":
        if raw != X1_REQUEST:
            raise ValueError("X1 admits only the frozen full-domain request")
        from verification.research import x1_commons
        from .x1_candidate import evaluate
        result = evaluate(x1_commons, strict_loads((private / CERTIFICATE).read_bytes()))
        check = {"numeric_status": "VERIFIED_EXACT_RATIONAL", "lean_status": "NOT_EXECUTED",
                 "original_regime_certificate": False, "empirical_identification": "NOT_IDENTIFIED"}
    else:
        from verification.research.approx_equilibrium.__main__ import candidate
        from verification.research.approx_equilibrium.checker import check as recheck
        result = candidate(raw)
        check = recheck(raw, result)
    return {"format": FORMAT, "kind": kind, "request_sha256": sha256(request).hexdigest(),
            "source_sha256": selected, "scientific_scope": "CONSTRUCTED_FINITE_MODEL",
            "authority": "RESEARCH_CANDIDATE", "verification": check, "result": result}


def worker(checkout, request, expected, private):
    single_worker()
    receipt = compute(read_file(request, MAX_BYTES), Path(checkout), Path(private))
    data = canonical_bytes(receipt)
    if len(data) + 1 > RECEIPT_LIMIT:
        raise ValueError("candidate receipt exceeds wire limit")
    if expected:
        given = strict_loads(read_file(expected, RECEIPT_LIMIT), max_bytes=RECEIPT_LIMIT)
        if canonical_bytes(given) != data:
            raise ValueError("candidate receipt mismatch")
    sys.stdout.buffer.write(data + b"\n")


def run(request, output, checkout, expected=None):
    if sys.platform != "linux" or not hasattr(os, "pidfd_open"):
        raise ValueError("candidate requires the Linux single-worker profile")
    limits = limits_from_env()
    package = str(Path(__file__).resolve().parents[1])
    launcher = ("import sys; sys.path.insert(0, sys.argv[1]); "
                "from permansson_app.benchmark_candidate import worker; worker(*sys.argv[2:])")
    with tempfile.TemporaryDirectory() as private, tempfile.NamedTemporaryFile(dir=output.parent) as stage:
        command = [sys.executable, "-I", "-S", "-B", "-c", launcher, package, str(checkout.resolve()),
                   str(request.absolute()), str(expected.absolute()) if expected else "", private]
        code, metrics = bounded_worker(command, limits, stage)
        if code:
            stage.seek(max(0, os.fstat(stage.fileno()).st_size - 512))
            detail = stage.read(512).decode("utf-8", "replace").strip()
            raise ValueError(f"candidate worker exited {code}: {detail}")
        stage.seek(0)
        data = stage.read(RECEIPT_LIMIT + 1)
        if not data.endswith(b"\n") or len(data) > RECEIPT_LIMIT:
            raise ValueError("incomplete or oversize candidate result")
        report = {"format": "Permansson.App.BenchmarkRun.v1", "receipt_bytes": len(data),
                  "receipt_sha256": sha256(data).hexdigest(), "configured_limits": vars(limits),
                  "verified_prior_receipt": expected is not None, **metrics}
        if len(data) + len(canonical_bytes(report)) + 1 > min(limits.output_bytes, limits.stream_bytes):
            raise ValueError("aggregate candidate output exceeds budget")
        os.link(stage.name, output)
        return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("request", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--checkout", required=True, type=Path)
    p.add_argument("--verify", type=Path)
    args = p.parse_args()
    try:
        report = run(args.request, args.output, args.checkout, args.verify)
        sys.stdout.buffer.write(canonical_bytes(report) + b"\n")
    except (AppError, OSError, ValueError, subprocess.TimeoutExpired) as exc:
        p.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
