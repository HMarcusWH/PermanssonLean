"""Compile literal finite-law receipts and reject their semantic mutations.

This is an explicit checkout receiving-proof qualification command, separate
from fast numeric tests and installed-distribution qualification. It requires
the already-built pinned receiving dependencies. Missing imports, a timeout,
or a memory failure is never accepted as a semantic negative control.
"""
from __future__ import annotations

import argparse
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


FORMAT = "Permansson.Research.MathFoundationReplay.v2"
REQUIRED_CASES = (
    "history_rational", "history_unstable_one_tick", "belief_tree",
    "belief_absent_policy", "identified_exact", "identified_counts",
    "outer_interval", "outer_triangle",
)


def _digest(data: bytes) -> str:
    return sha256(data).hexdigest()


def _expected_axiom_declarations(source: str) -> tuple[str, ...]:
    """Use the same closed emitter inventory as installed receiving replay."""
    app = Path(__file__).resolve().parents[2] / "apps/permansson/application-successor/src"
    if str(app) not in sys.path:
        sys.path.insert(0, str(app))
    from permansson_app.federation.provider_registry_v2 import _declarations
    return _declarations(source)


def _checked_axiom_output(source: str, raw: bytes) -> bool:
    expected = set(_expected_axiom_declarations(source))
    observed = {}
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    text = raw.decode(errors="replace")
    pattern = (r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
               r"does not depend on any axioms)")
    for match in re.finditer(pattern, text, re.S):
        name, group = match.groups()
        if name in observed:
            return False
        axioms = {item.strip() for item in (group or "").split(",") if item.strip()}
        if not axioms <= permitted:
            return False
        observed[name] = axioms
    return set(observed) == expected


def fixture_sources(repo: Path):
    """Produce from the existing original neutral examples and exact receivers."""
    app = repo / "apps/permansson/application-successor/src"
    sys.path[:0] = [str(app), str(repo / "verification/research"),
                    str(repo / "apps/permansson/application-successor/tests")]
    from permansson_app.composition_v2.belief import compute as belief_compute
    from permansson_app.composition_v2.identified_set import compute as identified_compute
    from permansson_app.identification.outer_set_v2 import check as outer_check, emit_source as outer_emit
    from permansson_app.proof.belief_law_v2 import emit_source as belief_emit
    from permansson_app.proof.history_quotient_v2 import emit_source as history_emit
    from permansson_app.proof.identified_set_v2 import emit_source as identified_emit
    from permansson_app.receipts.history_evidence_v2 import compute as history_compute
    from test_belief_receiving_v2 import sample
    from test_composition_belief_feasibility_provider import fixture, request as belief_fixture
    from test_history_quotient_reflection_v2 import rational_fixture, one_tick_fixture
    from test_identified_outer_set_v2 import interval_fixture, triangle_fixture
    from test_identified_set_receiving_v2 import example

    cases = []
    for name, request in (("history_rational", rational_fixture()),
                          ("history_unstable_one_tick", one_tick_fixture())):
        evidence = history_compute(request)
        source = history_emit(request, evidence)
        # A wrong positive restart probability must fail the exact same
        # original past-law reflection; no syntax or import is changed.
        mutant, count = re.subn(r"(def support :[^\n]*?)(?=\n)",
                                lambda m: "def support : Fin 2 → ℚ := fun _ => 0", source, count=1)
        if count != 1:
            raise ValueError("history source layout changed")
        cases.append((name, request, evidence, source, mutant))
    for name, request in (("belief_tree", sample()),
                          ("belief_absent_policy", belief_fixture(fixture(mixed=True, reward=0)))):
        evidence = belief_compute(request)
        source, _ = belief_emit(request, evidence)
        if evidence["provider"] is not None:
            mutant, count = re.subn(r"def optimum : ℚ := [^\n]+",
                                    "def optimum : ℚ := 100", source, count=1)
        else:
            # The selected model has no common legal complete policy. Its
            # actual option-valued result cannot be replaced with Some zero.
            mutant, count = re.subn(r"(theorem absent :[^\n]*?)= none",
                                    r"\1= some 0", source, count=1)
        if count != 1:
            raise ValueError("belief source layout changed")
        cases.append((name, request, evidence, source, mutant))
    for name, request in (("identified_exact", example()), ("identified_counts", example(exact=False))):
        evidence = identified_compute(request)
        source, _ = identified_emit(request, evidence)
        mutant, count = re.subn(r"def admitted :[^\n]+", lambda m: m[0].replace("true", "false"),
                                source, count=1)
        if count != 1 or mutant == source:
            raise ValueError("identified-set source layout or selected model set changed")
        cases.append((name, request, evidence, source, mutant))
    for name, request in (("outer_interval", interval_fixture()), ("outer_triangle", triangle_fixture())):
        evidence = outer_check(request)
        source, _ = outer_emit(request, evidence)
        mutant, count = re.subn(r"def upperDual :[^\n]+",
                                lambda m: re.sub(r":=.+", ":= fun _ => 0", m[0]), source, count=1)
        if count != 1 or mutant == source:
            raise ValueError("outer-set source layout changed")
        cases.append((name, request, evidence, source, mutant))
    if tuple(item[0] for item in cases) != REQUIRED_CASES:
        raise ValueError("receiving proof case inventory differs")
    return cases


def replay(repo: Path, output: Path, compiler: Path, timeout: int = 300):
    repo, output, compiler = repo.resolve(), output.resolve(), compiler.resolve(strict=True)
    if output == repo or repo in output.parents:
        raise ValueError("qualification evidence must be outside the source checkout")
    output.mkdir(parents=True, exist_ok=True)
    version = subprocess.run([str(compiler), "--version"], capture_output=True, check=True,
                             text=True, timeout=15).stdout.strip()
    if "version 4.34.0," not in version:
        raise ValueError("receiving compiler is not the selected Lean 4.34.0 runtime")
    packages = sorted((repo / ".lake/packages").iterdir())
    environment = os.environ.copy()
    environment["LEAN_NUM_THREADS"] = "1"
    environment["LEAN_PATH"] = os.pathsep.join([
        str(repo / ".lake/build/lib/lean"), *(str(p / ".lake/build/lib/lean") for p in packages)])
    cases = fixture_sources(repo)
    scope = {"format": FORMAT, "status": "FROZEN_BEFORE_EXECUTION",
             "compiler": {"path": str(compiler), "sha256": _digest(compiler.read_bytes()), "version": version},
             "cases": [{"id": name, "source_sha256": _digest(source.encode()),
                        "semantic_negative_sha256": _digest(mutant.encode()),
                        "axiom_declarations": list(_expected_axiom_declarations(source))}
                       for name, _, _, source, mutant in cases]}
    (output / "scope.json").write_text(json.dumps(scope, indent=2) + "\n")
    results = []
    for name, request, evidence, source, mutant in cases:
        (output / (name + ".request.json")).write_text(json.dumps(request, indent=2) + "\n")
        (output / (name + ".receipt.json")).write_text(json.dumps(evidence, indent=2) + "\n")
        for negative, content in ((False, source), (True, mutant)):
            identifier = name + ("_semantic_negative" if negative else "_positive")
            path = output / (identifier + ".lean")
            path.write_text(content)
            start = time.monotonic()
            try:
                result = subprocess.run([str(compiler), "-j1", "-M4500", str(path)], cwd=repo,
                                        env=environment, capture_output=True, timeout=timeout)
                raw = result.stdout + result.stderr
                code = result.returncode
                infrastructure = bool(re.search(
                    rb"unknown module|object file .* does not exist|memory_exception|excessive memory|"
                    rb"stack overflow|invalid header|failed to open|failed to load|"
                    rb"maximum number of heartbeats|\(deterministic\) timeout", raw, re.I))
                axiom_checked = _checked_axiom_output(content, raw) if not negative else False
                passed = (code == 0 and not negative) or (
                    negative and code == 1 and not infrastructure and b"error:" in raw)
                if not negative and not axiom_checked:
                    passed = False
                status = ("SEMANTIC_REJECTION_OBSERVED" if negative else "COMPILED") if passed else (
                    "INFRASTRUCTURE_FAILURE" if infrastructure else "FAILED")
            except subprocess.TimeoutExpired as failure:
                raw = (failure.stdout or b"") + (failure.stderr or b"")
                code, passed, status = None, False, "TIMEOUT"
            (output / (identifier + ".log")).write_bytes(raw)
            row = {"id": identifier, "status": status, "exit_code": code,
                   "elapsed_seconds": round(time.monotonic() - start, 6),
                   "source_sha256": _digest(content.encode()), "log_sha256": _digest(raw)}
            results.append(row)
            report = {**scope, "status": "PASSED" if len(results) == 2*len(cases) and
                      all(r["status"] in ("COMPILED", "SEMANTIC_REJECTION_OBSERVED") for r in results)
                      else "IN_PROGRESS" if passed else "FAILED", "results": results,
                      "scope_limits": ["checkout receiving proof execution", "no installed distribution claim",
                                       "no native foreign provider replay", "no independent scientific acceptance"]}
            (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
            print(identifier, status, flush=True)
            if not passed:
                print(raw.decode(errors="replace")[-6000:], flush=True)
                return False
    return True


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=300)
    args = parser.parse_args(argv)
    if not 1 <= args.timeout <= 1800:
        parser.error("timeout must be in 1..1800 seconds")
    return 0 if replay(args.repo, args.output, args.compiler, args.timeout) else 1


if __name__ == "__main__":
    raise SystemExit(main())
