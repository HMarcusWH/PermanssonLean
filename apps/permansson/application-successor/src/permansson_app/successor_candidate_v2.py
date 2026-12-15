"""Run a native request or explore the research calculations.

Use --research-list, --research-example OPERATION or --research-all NEW_DIRECTORY.
The request and output arguments run both research and existing V2 inputs.

python -m permansson_app.successor_candidate_v2 REQUEST OUTPUT [--verify RECEIPT]

Every numeric route reuses an existing producer and independent checker.
Receiving-source routes emit a checked literal source candidate, not an
execution certificate. External executables and active registry changes are
outside this entry point. The whole producer/checker run has one bounded
single worker; it cannot start subprocesses, and dies if its supervisor dies.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile

from .benchmark_candidate import read_file, RECEIPT_LIMIT
from .budget import limits_from_env
from .candidate_registry_v2 import require_worker_platform, select
from .candidate_reports_v2 import result_receipt
from .errors import AppError
from .identity import canonical_bytes
from .single_worker import bounded_worker, single_worker
from .strict_json import MAX_BYTES, strict_loads

REQUEST = "Permansson.App.SuccessorCandidateRequest.v2"


def _keys(value, expected):
    if type(value) is not dict or set(value) != set(expected):
        raise ValueError("candidate subject fields differ from the selected contract")


def _dispatch(request):
    name, mode, subject = request["profile"], request["mode"], request["subject"]
    source = None
    if name == "identified_model_set" and mode == "receiving_source":
        from .composition_v2.identified_set import compute as identified
        from .proof.identified_set_v2 import emit_source
        evidence = identified(subject)
        source, proof_scope = emit_source(subject, evidence)
        result = {"evidence": evidence, "receiving_scope": proof_scope}
    elif name == "history_quotient" and mode == "receiving_source":
        from .receipts.history_evidence_v2 import compute as history_evidence
        from .proof.history_quotient_v2 import emit_source
        result = history_evidence(subject)
        source = emit_source(subject, result)
    elif name in ("equilibrium_transport", "history_quotient", "ct_uniformization",
                "identified_model_set", "theorem_evidence"):
        from .generalized_candidate import REQUEST as OLD_REQUEST, compute as generalized
        old_mode = {"exact_numeric": "exact", "conditional_numeric": "conditional",
                    "interval_numeric": "interval", "evidence_only": "evidence_only"}.get(mode)
        if mode == "receiving_source":
            old_mode = "interval" if name == "ct_uniformization" else "exact"
        old_request = {"format": OLD_REQUEST, "capability": name,
                       "mode": old_mode, "subject": subject}
        old_receipt = generalized(old_request)
        result = old_receipt["result"]
        if mode == "receiving_source":
            from .proof.generalized import instance
            source = instance(old_request, old_receipt)
    elif name == "typed_exchange":
        from .federation.typed_exchange_v2 import exchange, verify_exchange
        _keys(subject, ("source_profile", "target_profile", "source_utf8", "expected", "orders"))
        if type(subject["source_utf8"]) is not str:
            raise ValueError("typed exchange requires exact UTF-8 source text")
        raw = subject["source_utf8"].encode("utf-8", "strict")
        target, witness = exchange(raw, subject["source_profile"], subject["target_profile"],
                                   subject["expected"], subject["orders"])
        verify_exchange(raw, target, witness, subject["expected"], subject["source_profile"],
                        subject["target_profile"], subject["orders"])
        result = {"target_utf8": target.decode("utf-8"), "witness": witness}
    elif name == "scalar_exp":
        from .federation.exp_enclosure_v2 import reference_enclosure, verify_enclosure, check_receipt
        result = verify_enclosure(subject, [str(x) for x in reference_enclosure(subject)])
        if not check_receipt(subject, result):
            raise ValueError("independent scalar enclosure check failed")
    elif name == "source_lineage":
        from .domain.lineage_v2 import assess_lineage
        _keys(subject, ("manifest", "source_utf8", "expected_roles"))
        if (type(subject["source_utf8"]) is not dict or
                not all(type(k) is str and type(v) is str for k, v in subject["source_utf8"].items())):
            raise ValueError("lineage requires bounded named literal UTF-8 sources")
        sources = {k: v.encode("utf-8", "strict") for k, v in subject["source_utf8"].items()}
        result = assess_lineage(subject["manifest"], sources, expected_roles=subject["expected_roles"])
    elif name == "affine_outer_set":
        from .identification.outer_set_v2 import check, verify_receipt, emit_source
        result = check(subject)
        if not verify_receipt(subject, result):
            raise ValueError("independent affine outer-set check failed")
        if mode == "receiving_source":
            source, proof_scope = emit_source(subject, result)
            result = {"receipt": result, "receiving_scope": proof_scope}
    elif name == "finite_belief":
        from .composition_v2.belief import compute as belief_evidence
        result = belief_evidence(subject)
        if mode == "receiving_source":
            from .proof.belief_law_v2 import emit_source
            source, proof_scope = emit_source(subject, result)
            result = {"evidence": result, "receiving_scope": proof_scope}
    elif name == "benchmark":
        from .benchmarks_v2.installed import compute_installed
        result = compute_installed(canonical_bytes(subject))
    elif name == "native_r1_r5":
        from .composition_v2.graph import compute_installed
        result = compute_installed(canonical_bytes(subject))
    elif name == "composition_graph":
        from .composition_v2.graph import compute_graph, emit_graph_source
        result = compute_graph(subject)
        if mode == "receiving_source":
            source = emit_graph_source(subject, result)
    elif name in ("r6_marked_path", "r7_clock_margin"):
        if name == "r6_marked_path":
            from .composition_v2.equilibrium_path import compute as composed
            from .proof.equilibrium_path_v2 import emit_source
        else:
            from .composition_v2.clock_margin import compute as composed
            from .proof.clock_margin_v2 import emit_source
        result = composed(subject)
        if mode == "receiving_source":
            source, proof_scope = emit_source(subject, result)
            result = {"evidence": result, "receiving_scope": proof_scope}
    elif name == "finite_law":
        from .federation.finite_law_v2 import compute as finite_law
        result = finite_law(subject)
    elif name == "observation_history":
        from .federation.observation_history_v2 import compute as observation_history
        result = observation_history(subject)
    elif name == "identification_assurance":
        from .federation.identification_assurance_v2 import compute as identification_assurance
        result = identification_assurance(subject)
    elif name == "nonfinite_evidence":
        from .expert.theorem_evidence_v2 import lookup
        result = lookup(subject)
    elif name == "nonfinite_dirac":
        from .expert.theorem_evidence_v2 import prepare_dirac
        result = prepare_dirac(subject)
        source = result["source"]
    else:
        # Registry and dispatch must evolve together. No permissive fallback.
        raise ValueError("registered candidate has no executable receiver")
    return result, source


def compute(raw, prior=None):
    """Compute inside the bounded worker; bind literal and semantic input bytes.

    This function is not itself a process sandbox. The supported public API is
    run(), which restricts the process before reading or parsing the request.
    """
    if type(raw) is not bytes or len(raw) > MAX_BYTES:
        raise ValueError("candidate requires bounded literal request bytes")
    request = strict_loads(raw, max_bytes=MAX_BYTES)
    if type(request) is dict and request.get("format") == "Permansson.App.ResearchRequest.v1":
        from .research import evaluate
        receipt = evaluate(request, raw)
        if prior is not None and canonical_bytes(prior) != canonical_bytes(receipt):
            raise ValueError("prior receipt has a different subject, result, literal bytes or authority")
        return receipt
    _keys(request, ("format", "profile", "mode", "subject"))
    if request["format"] != REQUEST or type(request["subject"]) is not dict:
        raise ValueError("invalid versioned candidate request")
    profile = select(request["profile"], request["mode"])
    result, source = _dispatch(request)
    receipt = result_receipt(request, raw, profile, result, source)
    if prior is not None and canonical_bytes(prior) != canonical_bytes(receipt):
        raise ValueError("prior receipt has a different subject, result, literal bytes or authority")
    return receipt


def worker(request, expected):
    single_worker()  # before untrusted file I/O, parsing or arithmetic
    raw = read_file(Path(request), MAX_BYTES)
    prior = strict_loads(read_file(Path(expected), RECEIPT_LIMIT),
                         max_bytes=RECEIPT_LIMIT) if expected else None
    if expected and type(prior) is not dict:
        raise ValueError("prior receipt must be a JSON object")
    data = canonical_bytes(compute(raw, prior)) + b"\n"
    if len(data) > RECEIPT_LIMIT:
        raise ValueError("candidate result exceeds output budget")
    sys.stdout.buffer.write(data)


def run(request, output, expected=None):
    selected_platform = require_worker_platform()
    request, output = Path(request).absolute(), Path(output).absolute()
    expected = Path(expected).absolute() if expected is not None else None
    limits = limits_from_env()
    package = str(Path(__file__).resolve().parents[1])
    # Install parent-death handling and close the launch race before imports.
    launcher = ("import os,sys,ctypes; libc=ctypes.CDLL(None); "
                "os._exit(125) if libc.prctl(1,9,0,0,0) or os.getppid()!=int(sys.argv[4]) else None; "
                "sys.path.insert(0,sys.argv[1]); "
                "from permansson_app.successor_candidate_v2 import worker; worker(sys.argv[2],sys.argv[3])")
    command = [sys.executable, "-I", "-S", "-B", "-c", launcher, package,
               str(request), str(expected) if expected else "", str(os.getpid())]
    with tempfile.NamedTemporaryFile(dir=output.parent, prefix=".candidate-v2-") as stage:
        code, metrics = bounded_worker(command, limits, stage)
        if code:
            stage.seek(max(0, os.fstat(stage.fileno()).st_size - 512))
            raise ValueError(f"candidate worker exited {code}: " + stage.read(512).decode("utf-8", "replace"))
        stage.seek(0)
        data = stage.read(RECEIPT_LIMIT + 1)
        if not data.endswith(b"\n") or len(data) > RECEIPT_LIMIT:
            raise ValueError("candidate output is incomplete or exceeds the fixed byte ceiling")
        report = {"format": "Permansson.App.SuccessorCandidateRun.v2",
                  "platform": selected_platform, "enforcement": "single_worker_no_fork",
                  "receipt_sha256": sha256(data).hexdigest(), "receipt_bytes": len(data),
                  "verified_prior": expected is not None, "configured_limits": vars(limits),
                  "release_authorized": False, **metrics}
        if len(data) + len(canonical_bytes(report)) + 1 > min(limits.stream_bytes, limits.output_bytes):
            raise ValueError("candidate output and supervisor report exceed aggregate byte budget")
        os.link(stage.name, output)  # atomic, refuses an existing result including racing writers
        return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0].startswith("--research-"):
        from .research import commands
        try:
            return commands(argv, run)
        except (AppError, OSError, ValueError, RecursionError, subprocess.TimeoutExpired) as exc:
            parser.exit(1, f"{exc}\n")
    parser.add_argument("request", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args(argv)
    def cancel(signum, frame):
        raise KeyboardInterrupt
    signal.signal(signal.SIGTERM, cancel)
    try:
        report = run(args.request, args.output, args.verify)
        sys.stdout.buffer.write(canonical_bytes(report) + b"\n")
        return 0
    except (AppError, OSError, ValueError, UnicodeError, RecursionError, subprocess.TimeoutExpired) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
