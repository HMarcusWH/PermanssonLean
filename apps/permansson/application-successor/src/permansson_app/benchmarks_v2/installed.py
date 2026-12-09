"""Run the fixed packaged X1 or bounded AE candidate in one isolated worker.

python -m permansson_app.benchmarks_v2 REQUEST OUTPUT [--verify RECEIPT]

This versioned route needs no source checkout. It reuses the original producer
and independent checker under their exact existing limits. Installed sources
are receiver-owned data, checked before import. No native provider or Lean
execution is implied by a numerical receipt.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from ..benchmark_candidate import compute as compute_legacy
from ..benchmark_candidate import read_file, RECEIPT_LIMIT
from ..budget import limits_from_env
from ..errors import AppError
from ..identity import canonical_bytes
from ..single_worker import bounded_worker, single_worker
from ..strict_json import MAX_BYTES, strict_loads
from .source_contract import BUNDLE_SHA256, staged_sources

FORMAT = "Permansson.App.InstalledBenchmarkCandidate.v2"


def compute_installed(raw_request):
    """Compute once inside the caller's already bounded, isolated worker.

    This function owns the source boundary, not the process budget. Public
    callers use ``run``; the unified candidate worker can reuse this entry
    point after installing its own single-worker resource restrictions.
    No caller-controlled source path or preloaded research module is accepted.
    """
    if any(name == "verification" or name.startswith("verification.") for name in sys.modules):
        raise ValueError("ambient research modules are outside the installed source boundary")
    if not isinstance(raw_request, bytes) or len(raw_request) > MAX_BYTES:
        raise ValueError("installed benchmark requires bounded request bytes")
    with staged_sources() as checkout, tempfile.TemporaryDirectory() as private:
        candidate = compute_legacy(raw_request, checkout, Path(private))
    return {
        "format": FORMAT,
        "source_mode": "PACKAGED_FIXED_SOURCE_CLOSURE",
        "bundle_sha256": BUNDLE_SHA256,
        "candidate": candidate,
    }


def worker(request, expected):
    """Only invoked by the fresh -I -S -B worker launcher."""
    single_worker()
    receipt = compute_installed(read_file(Path(request), MAX_BYTES))
    data = canonical_bytes(receipt)
    if len(data) + 1 > RECEIPT_LIMIT:
        raise ValueError("installed benchmark receipt exceeds byte budget")
    if expected:
        prior = strict_loads(read_file(Path(expected), RECEIPT_LIMIT), max_bytes=RECEIPT_LIMIT)
        if canonical_bytes(prior) != data:
            raise ValueError("installed benchmark receipt mismatch")
    sys.stdout.buffer.write(data + b"\n")


def run(request, output, expected=None):
    """Bound producer and checker together and publish one complete result atomically."""
    request, output = Path(request), Path(output)
    expected = None if expected is None else Path(expected)
    if sys.platform != "linux" or not hasattr(os, "pidfd_open"):
        raise ValueError("installed benchmark candidate requires the Linux single-worker profile")
    limits = limits_from_env()
    package = str(Path(__file__).resolve().parents[2])
    launcher = (
        "import ctypes,os,sys; libc=ctypes.CDLL(None,use_errno=True); "
        "os._exit(125) if libc.prctl(1,9,0,0,0) or os.getppid()!=int(sys.argv[1]) else None; "
        "sys.path.insert(0, sys.argv[2]); "
        "from permansson_app.benchmarks_v2.installed import worker; worker(*sys.argv[3:])"
    )
    with tempfile.NamedTemporaryFile(dir=output.parent) as stage:
        command = [
            sys.executable, "-I", "-S", "-B", "-c", launcher, str(os.getpid()), package,
            str(request.absolute()), str(expected.absolute()) if expected else "",
        ]
        code, metrics = bounded_worker(command, limits, stage)
        if code:
            stage.seek(max(0, os.fstat(stage.fileno()).st_size - 512))
            detail = stage.read(512).decode("utf-8", "replace").strip()
            raise ValueError(f"installed benchmark worker exited {code}: {detail}")
        stage.seek(0)
        data = stage.read(RECEIPT_LIMIT + 1)
        if not data.endswith(b"\n") or len(data) > RECEIPT_LIMIT:
            raise ValueError("incomplete or oversize installed benchmark result")
        report = {
            "format": "Permansson.App.InstalledBenchmarkRun.v2",
            "receipt_bytes": len(data),
            "receipt_sha256": sha256(data).hexdigest(),
            "configured_limits": vars(limits),
            "verified_prior_receipt": expected is not None,
            "source_mode": "PACKAGED_FIXED_SOURCE_CLOSURE",
            "bundle_sha256": BUNDLE_SHA256,
            **metrics,
        }
        if len(data) + len(canonical_bytes(report)) + 1 > min(limits.output_bytes, limits.stream_bytes):
            raise ValueError("aggregate installed benchmark output exceeds budget")
        os.link(stage.name, output)
        return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args(argv)
    try:
        report = run(args.request, args.output, args.verify)
        sys.stdout.buffer.write(canonical_bytes(report) + b"\n")
        return 0
    except (AppError, OSError, ValueError, subprocess.TimeoutExpired) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
