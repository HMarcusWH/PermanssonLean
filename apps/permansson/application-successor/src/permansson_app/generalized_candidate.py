"""Run a staged finite capability, or independently check a prior receipt.

python -m permansson_app.generalized_candidate REQUEST OUTPUT [--verify RECEIPT]
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

from .benchmark_candidate import read_file, RECEIPT_LIMIT
from .budget import limits_from_env
from .errors import AppError
from .identity import canonical_bytes, semantic_identity
from .reports import DIMENSIONS
from .single_worker import bounded_worker, single_worker
from .strict_json import strict_loads, MAX_BYTES

REQUEST = "Permansson.Research.GeneralizedCandidateRequest.v1"
RECEIPT = "Permansson.Research.GeneralizedCandidateReceipt.v1"
MODES = {"equilibrium_transport": {"exact"}, "history_quotient": {"exact"}, "theorem_evidence": {"evidence_only"},
         "ct_uniformization": {"interval"}, "identified_model_set": {"exact", "conditional"}}


def compute(request, prior=None):
    if (type(request) is not dict or set(request) != {"format","capability","mode","subject"}
            or request["format"] != REQUEST or type(request["subject"]) is not dict):
        raise ValueError("invalid versioned candidate request")
    cap, mode, subject = request["capability"], request["mode"], request["subject"]
    if type(cap) is not str or type(mode) is not str or mode not in MODES.get(cap, ()):
        raise ValueError("unknown capability or unsupported mode")
    if cap == "equilibrium_transport":
        from .engines.equilibrium_transport import produce
        from .receipts.equilibrium_transport import verify
    elif cap == "history_quotient":
        from .engines.history_quotient import produce
        from .receipts.history_quotient import check as verify
    elif cap == "ct_uniformization":
        from .engines.ct_interval import produce
        from .receipts.ct_interval import verify
    elif cap == "theorem_evidence":
        from .proof.generalized_catalog import lookup as produce, check as verify
    else:
        from .identification.checker import check
        from .identification.replay import verify
        if set(subject) != {"design","data","freeze"} or not isinstance(subject["data"],dict):
            raise ValueError("expected design, data and freeze")
        if subject["data"].get("kind") != {"exact":"exact_law","conditional":"categorical_counts"}[mode]:
            raise ValueError("mode and observation evidence differ")
        def produce(s):
            return check(s["design"],s["data"],s["freeze"])
    if prior is not None and (type(prior) is not dict or "result" not in prior):
        raise ValueError("expected a complete prior candidate receipt")
    result = produce(subject) if prior is None else prior["result"]
    if not verify(subject,result):
        raise ValueError("independent result check failed")
    dimensions = dict.fromkeys(DIMENSIONS, "UNASSESSED")
    dimensions["scope"] = "SUPPORTED"
    dimensions["source" if cap == "theorem_evidence" else "numeric"] = "SUPPORTED"
    receipt = {"format": RECEIPT, "capability":cap,"mode":mode,
               "request_identity":semantic_identity("generalized-dynamics-candidate",request),
               "result":result,"scientific_certificate_dimensions":dimensions,
               "release_authorized":False,"lean_executed":False}
    if prior is not None and canonical_bytes(receipt) != canonical_bytes(prior):
        raise ValueError("prior receipt belongs to a different subject, mode or authority")
    return receipt


def worker(request, expected):
    single_worker()
    raw = strict_loads(read_file(request,MAX_BYTES))
    prior = strict_loads(read_file(expected,RECEIPT_LIMIT),max_bytes=RECEIPT_LIMIT) if expected else None
    data = canonical_bytes(compute(raw,prior)) + b"\n"
    if len(data)>RECEIPT_LIMIT:
        raise ValueError("candidate receipt exceeds output budget")
    sys.stdout.buffer.write(data)


def run(request, output, expected=None):
    if sys.platform != "linux" or platform.machine() != "x86_64" or not hasattr(os,"pidfd_open"):
        raise ValueError("candidate worker requires Linux x86_64 with pidfd and seccomp")
    limits = limits_from_env()
    # Import from this installed package under isolated Python. All untrusted
    # input, parsing, rational arithmetic and rechecking stay in one limited worker.
    package = str(Path(__file__).resolve().parents[1])
    launcher = ("import sys; sys.path.insert(0,sys.argv[1]); "
                "from permansson_app.generalized_candidate import worker; worker(*sys.argv[2:])")
    cmd = [sys.executable,"-I","-S","-B","-c",launcher,package,str(request.absolute()),
           str(expected.absolute()) if expected else ""]
    with tempfile.NamedTemporaryFile(dir=output.parent) as stage:
        rc, metrics = bounded_worker(cmd,limits,stage)
        if rc:
            stage.seek(max(0,os.fstat(stage.fileno()).st_size-512))
            raise ValueError(f"candidate worker failed ({rc}): {stage.read(512).decode(errors='replace')}")
        stage.seek(0)
        data = stage.read(RECEIPT_LIMIT+1)
        if not data.endswith(b"\n") or len(data)>RECEIPT_LIMIT:
            raise ValueError("incomplete or oversize result")
        report = {"receipt_sha256":sha256(data).hexdigest(),"receipt_bytes":len(data),
                  "verified_prior":expected is not None,**metrics}
        if len(data)+len(canonical_bytes(report))+1 > min(limits.stream_bytes,limits.output_bytes):
            raise ValueError("aggregate output exceeds run budget")
        os.link(stage.name,output)
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--verify",type=Path)
    args = parser.parse_args()
    try:
        report = run(args.request,args.output,args.verify)
        sys.stdout.buffer.write(canonical_bytes(report)+b"\n")
    except (AppError,OSError,ValueError,subprocess.TimeoutExpired) as exc:
        parser.exit(1,f"{exc}\n")


if __name__ == "__main__":
    main()
