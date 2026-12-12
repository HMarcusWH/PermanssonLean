"""Compile literal finite-law receipts and independently refute their mutations.

This is an explicit checkout receiving-proof qualification command, separate
from fast numeric tests and installed-distribution qualification. It requires
the already-built pinned receiving dependencies. Missing imports, a timeout,
or a memory failure is never accepted as a semantic negative control. A negative
requires both the successful paired positive and a separately compiled proof of
the negation of its exact closed obligation. Compiler failure alone proves none
of these facts. This observer is not an installed or release qualification gate.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

try:
    from .math_foundation_witnesses_v2 import OBLIGATIONS, negative_witness_source
except ImportError:  # Direct execution of this file, not package import.
    from math_foundation_witnesses_v2 import OBLIGATIONS, negative_witness_source


FORMAT = "Permansson.Research.MathFoundationReplay.v2"
REJECTION_POLICY = "Permansson.SemanticRejection.PairedExactNegation.v1"
REQUIRED_CASES = (
    "history_rational", "history_unstable_one_tick", "belief_tree",
    "belief_absent_policy", "identified_exact", "identified_counts",
    "outer_interval", "outer_triangle",
)
PLANNED_FAILURES = {
    "history_rational": ("support_checked", "support_positive"),
    "history_unstable_one_tick": ("support_checked", "support_positive"),
    "belief_tree": ("receipt_checked",),
    "belief_absent_policy": ("absent", "no_legal_policy"),
    "identified_exact": ("selected_models",),
    "identified_counts": ("selected_models",),
    "outer_interval": ("upper_dual", "upper_gap"),
    "outer_triangle": ("upper_dual", "upper_gap"),
}
SCOPE_LIMITS = [
    "local checkout proof replay of eight fixed literal cases",
    "preconfigured receiving dependencies, not a fresh full dependency build",
    "no installed distribution qualification",
    "no native foreign provider replay or aggregate provider admission",
    "no authenticated hosted run, independent scientific acceptance or release authority",
]
_ROLES = ("positive", "negative", "witness")
_DIAGNOSTIC = re.compile(
    r"^([^\n]+\.lean):(\d+):(\d+):[ \t]*(error|warning)(?:\([^\n)]*\))?:[ \t]*(.*)$", re.M)
_RESOURCE_OR_LOAD = re.compile(
    r"unknown module|object file .* does not exist|memory_exception|excessive memory|"
    r"out of memory|allocation failed|stack overflow|invalid header|failed to open|"
    r"failed to load|failed to read file|maximum (?:number of heartbeats|recursion depth)|maxRecDepth|"
    r"heartbeats? (?:limit|exhausted)|resource (?:limit|exhausted)|segmentation fault|"
    r"\(deterministic\) timeout|timed? out|interrupted by signal", re.I)
_ELABORATION_FAILURE = re.compile(
    r"unknown (?:identifier|constant|namespace|tactic)|failed to synthesize|"
    r"failed to (?:infer|synthesize) (?:a |the )?(?:type|instance)|"
    r"typeclass (?:resolution|inference)|synthInstance|unexpected (?:token|end)|"
    r"unterminated|invalid (?:syntax|field|notation|parser)|parser error|"
    r"declaration has metavariables", re.I)


def _digest(data: bytes) -> str:
    return sha256(data).hexdigest()


def _expected_axiom_declarations(source: str) -> tuple[str, ...]:
    """Use the same closed emitter inventory as installed receiving replay."""
    app = Path(__file__).resolve().parents[2] / "apps/permansson/application-successor/src"
    if str(app) not in sys.path:
        sys.path.insert(0, str(app))
    from permansson_app.federation.provider_registry_v2 import _declarations
    from permansson_app.errors import AppError
    try:
        return _declarations(source)
    except AppError as exc:
        raise ValueError("receiving axiom declaration inventory is malformed") from exc


def _checked_axiom_output(source: str, raw: bytes) -> bool:
    try:
        expected = set(_expected_axiom_declarations(source))
        text = raw.decode("utf-8", errors="strict")
    except (ValueError, UnicodeError):
        return False
    observed = {}
    permitted = {"propext", "Classical.choice", "Quot.sound"}
    pattern = (r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|"
               r"does not depend on any axioms)[ \t]*$")
    matches = list(re.finditer(pattern, text, re.M))
    headings = re.findall(r"^'[^'\n]+' (?:depends on axioms:|does not depend on any axioms)", text, re.M)
    if len(matches) != len(headings):
        return False
    for match in matches:
        name, group = match.groups()
        if name in observed:
            return False
        items = [item.strip() for item in (group or "").split(",") if item.strip()]
        axioms = set(items)
        if len(items) != len(axioms) or not axioms <= permitted:
            return False
        observed[name] = axioms
    return set(observed) == expected


def semantic_mutation(case: str, source: str) -> str:
    """The one fixed literal edit for this case; no arbitrary failing source."""
    if case not in REQUIRED_CASES:
        raise ValueError("unsupported mathematical negative case")
    if case.startswith("history_"):
        mutant, count = re.subn(r"^def support :[^\n]+", "def support : Fin 2 → ℚ := fun _ => 0",
                                source, count=1, flags=re.M)
    elif case == "belief_tree":
        mutant, count = re.subn(r"^def optimum : ℚ := [^\n]+", "def optimum : ℚ := 100",
                                source, count=1, flags=re.M)
    elif case == "belief_absent_policy":
        mutant, count = re.subn(r"^(theorem absent :[^\n]*?)= none",
                                r"\1= some 0", source, count=1, flags=re.M)
    elif case.startswith("identified_"):
        mutant, count = re.subn(r"^def admitted :[^\n]+",
                                lambda m: m[0].replace("true", "false"), source, count=1, flags=re.M)
    else:
        mutant, count = re.subn(r"^def upperDual :[^\n]+",
                                lambda m: re.sub(r":=.+", ":= fun _ => 0", m[0]),
                                source, count=1, flags=re.M)
    if count != 1 or mutant == source:
        raise ValueError("fixed mathematical mutation no longer matches the paired positive")
    return mutant


def _theorem_spans(source: str) -> dict[str, tuple[int, int]]:
    commands = list(re.finditer(
        r"^(?:(?:noncomputable|private|protected)\s+)?"
        r"(?:theorem|def|instance|namespace|section|end|open|set_option|attribute|variable|#print)\b",
        source, re.M))
    spans = {}
    for index, command in enumerate(commands):
        theorem = re.match(r"theorem ([A-Za-z_][A-Za-z0-9_.]*)\b", source[command.start():])
        if theorem is None:
            continue
        name = theorem[1]
        if name in spans:
            raise ValueError("ambiguous receiving theorem name")
        start = source.count("\n", 0, command.start()) + 1
        stop = (source.count("\n", 0, commands[index + 1].start())
                if index + 1 < len(commands) else len(source.splitlines()))
        spans[name] = (start, stop)
    return spans


def freeze_case_sources(case: str, positive: bytes, mutant: bytes) -> dict:
    """Freeze the exact paired inputs and their independently compiled negation.

    Call before launching any of the three compiler processes. The returned
    hashes are selection data, not evidence that any process has executed.
    """
    if type(positive) is not bytes or type(mutant) is not bytes:
        raise ValueError("receiving sources must be exact UTF-8 bytes")
    if len(positive) > 2_097_152 or len(mutant) > 2_097_152:
        raise ValueError("receiving literal source exceeds its fixed replay budget")
    original, changed = positive.decode("utf-8"), mutant.decode("utf-8")
    if semantic_mutation(case, original) != changed:
        raise ValueError("negative is not the fixed mutation of this paired positive")
    witness = negative_witness_source(case, changed).encode("utf-8")
    spans = _theorem_spans(changed)
    if any(name not in spans for name in PLANNED_FAILURES[case]):
        raise ValueError("planned receiving obligation no longer exists")
    if OBLIGATIONS[case] != PLANNED_FAILURES[case][0]:
        raise ValueError("witness and negative classifier select different obligations")
    return {"id": case, "witness_source": witness,
            "source_sha256": {"positive": _digest(positive), "negative": _digest(mutant),
                              "witness": _digest(witness)},
            "primary_obligation": OBLIGATIONS[case],
            "planned_error_spans": {name: list(spans[name]) for name in PLANNED_FAILURES[case]},
            "axiom_declarations": {"positive": list(_expected_axiom_declarations(original)),
                                   "witness": list(_expected_axiom_declarations(witness.decode()))}}


def _diagnostics(output: bytes) -> tuple[str, list[dict]]:
    if type(output) is not bytes or len(output) > 16_777_216:
        raise ValueError("compiler output is not bounded literal bytes")
    text = output.decode("utf-8", errors="strict")
    matches = list(_DIAGNOSTIC.finditer(text))
    records = []
    for index, match in enumerate(matches):
        records.append({"path": match[1], "line": int(match[2]), "column": int(match[3]),
                        "kind": match[4], "message": text[match.start(5):
                            matches[index + 1].start() if index + 1 < len(matches) else len(text)]})
    # Unlocated errors cannot be assigned to the selected closed obligation.
    found = len(re.findall(r"(?m)^[^\n]*\berror(?:\([^\n)]*\))?:[^\n]*$", text))
    if found != sum(r["kind"] == "error" for r in records):
        raise ValueError("compiler error lacks an exact Lean source location")
    return text, records


def classify_semantic_rejection(case: str, *,
        positive_source: bytes, positive_output: bytes, positive_code: int | None,
        mutant_source: bytes, mutant_output: bytes, mutant_code: int | None,
        witness_source: bytes, witness_output: bytes, witness_code: int | None,
        frozen_source_hashes: dict[str, str], observed_source_hashes: dict[str, str]) -> dict:
    """Classify three actual local observations; failure alone is never evidence.

    Both hash maps are required: frozen selection and the bytes observed at
    each launch. Callers must also retain and check those source bytes after
    each process. This pure classifier authenticates neither a remote runner
    nor provider-supplied log text. The replay driver supplies actual subprocess
    observations; synthetic classifier tests confer no proof authority.
    """
    result = {"case": case, "accepted": False, "status": "NOT_QUALIFIED", "policy": REJECTION_POLICY,
              "scope_limits": SCOPE_LIMITS, "installed_qualification": False,
              "aggregate_provider_admission": False, "release_authorized": False}
    def reject(status, reason):
        return {**result, "status": status, "reason": reason}
    try:
        binding = freeze_case_sources(case, positive_source, mutant_source)
        if type(witness_source) is not bytes or witness_source != binding["witness_source"]:
            return reject("SOURCE_BINDING_FAILURE", "Witness is not the exact generated negation of the mutant obligation")
        if (type(frozen_source_hashes) is not dict or type(observed_source_hashes) is not dict or
                frozen_source_hashes != binding["source_sha256"] or
                observed_source_hashes != binding["source_sha256"]):
            return reject("SOURCE_BINDING_FAILURE", "Frozen, launch-observed and literal source hashes differ")
        result.update(source_sha256=binding["source_sha256"],
                      primary_obligation=binding["primary_obligation"],
                      planned_error_spans=binding["planned_error_spans"])
        outputs = {"positive": positive_output, "negative": mutant_output, "witness": witness_output}
        parsed = {role: _diagnostics(raw) for role, raw in outputs.items()}
        result["log_sha256"] = {role: _digest(raw) for role, raw in outputs.items()}
    except (ValueError, UnicodeError, KeyError) as exc:
        return reject("SOURCE_OR_DIAGNOSTIC_BINDING_FAILURE", str(exc))
    codes = {"positive": positive_code, "negative": mutant_code, "witness": witness_code}
    if any(type(code) is not int or code < 0 for code in codes.values()):
        return reject("INFRASTRUCTURE_FAILURE", "All three processes must terminate normally with observed integer exit codes")
    for role, (text, _) in parsed.items():
        if _RESOURCE_OR_LOAD.search(text):
            return reject("INFRASTRUCTURE_FAILURE", f"{role}: loading, recursion, heartbeat or resource failure")
        if _ELABORATION_FAILURE.search(text):
            return reject("ELABORATION_FAILURE", f"{role}: syntax, unknown identifier or missing typeclass is not semantic evidence")
    for role, source, code in (("positive", positive_source, positive_code),
                               ("witness", witness_source, witness_code)):
        text, records = parsed[role]
        if code != 0 or any(r["kind"] == "error" for r in records):
            return reject("PAIRED_PROOF_NOT_COMPILED", f"The {role} did not compile successfully")
        if re.search(r"declaration uses.*sorry", text, re.I) or not _checked_axiom_output(source.decode(), outputs[role]):
            return reject("AXIOM_AUDIT_FAILURE", f"The {role} lacks the complete clean declaration/axiom inventory")
    if mutant_code != 1:
        return reject("MUTANT_NOT_REJECTED", "The exact mutant must be rejected with Lean exit code 1")
    errors = [r for r in parsed["negative"][1] if r["kind"] == "error"]
    if not errors:
        return reject("UNPLANNED_DIAGNOSTIC", "No located rejection of the selected obligation was observed")
    primary = False
    scoped_errors = []
    filenames = {case + "_negative.lean", case + "_semantic_negative.lean"}
    for error in errors:
        if Path(error["path"]).name not in filenames:
            return reject("UNPLANNED_DIAGNOSTIC", "An error belongs to another source file")
        name = next((name for name, (start, stop) in binding["planned_error_spans"].items()
                     if start <= error["line"] <= stop), None)
        if name is None:
            return reject("UNPLANNED_DIAGNOSTIC", "An error occurs outside the fixed mutated obligations")
        message = error["message"]
        decision_failure = re.match(r"Tactic [`']decide[`'] (?:failed|proved that the proposition)", message, re.I)
        absent_consequence = (case == "belief_absent_policy" and name == "no_legal_policy" and
                              re.match(r"(?:Application )?type mismatch", message, re.I))
        if not decision_failure and not absent_consequence:
            return reject("UNPLANNED_DIAGNOSTIC", "The selected location has an unrecognized proof failure")
        primary = primary or name == binding["primary_obligation"]
        scoped_errors.append({"obligation": name, "line": error["line"], "column": error["column"],
                              "decision_reduction_stuck": "did not reduce" in message})
    if not primary:
        return reject("UNPLANNED_DIAGNOSTIC", "Only a downstream consequence failed; the primary obligation was not rejected")
    return {**result, "accepted": True, "status": "SEMANTIC_REJECTION_OBSERVED",
            "reason": "Paired positive and exact negation witness compiled with clean axioms; mutant failed only at planned obligations",
            "axiom_inventory_checked": {"positive": binding["axiom_declarations"]["positive"],
                                         "witness": binding["axiom_declarations"]["witness"]},
            "scoped_errors": scoped_errors}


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
        cases.append((name, request, evidence, source, semantic_mutation(name, source)))
    for name, request in (("belief_tree", sample()),
                          ("belief_absent_policy", belief_fixture(fixture(mixed=True, reward=0)))):
        evidence = belief_compute(request)
        source, _ = belief_emit(request, evidence)
        cases.append((name, request, evidence, source, semantic_mutation(name, source)))
    for name, request in (("identified_exact", example()), ("identified_counts", example(exact=False))):
        evidence = identified_compute(request)
        source, _ = identified_emit(request, evidence)
        cases.append((name, request, evidence, source, semantic_mutation(name, source)))
    for name, request in (("outer_interval", interval_fixture()), ("outer_triangle", triangle_fixture())):
        evidence = outer_check(request)
        source, _ = outer_emit(request, evidence)
        cases.append((name, request, evidence, source, semantic_mutation(name, source)))
    if tuple(item[0] for item in cases) != REQUIRED_CASES:
        raise ValueError("receiving proof case inventory differs")
    return cases


def freeze_replay_sources(repo: Path, output: Path, *, compiler_identity: dict | None = None):
    """Write all eight positives, mutants and witnesses before proof execution."""
    repo, output = repo.resolve(strict=True), output.resolve()
    if output == repo or repo in output.parents:
        raise ValueError("local proof replay evidence must be outside the source checkout")
    output.mkdir(parents=True, exist_ok=False)
    frozen, contents = [], {}
    for case, request, evidence, positive_text, mutant_text in fixture_sources(repo):
        positive, mutant = positive_text.encode(), mutant_text.encode()
        selection = freeze_case_sources(case, positive, mutant)
        sources = {"positive": positive, "negative": mutant, "witness": selection.pop("witness_source")}
        paths = {role: case + ("_semantic_negative" if role == "negative" else "_" + role) + ".lean"
                 for role in _ROLES}
        for role, raw in sources.items():
            (output / paths[role]).write_bytes(raw)
        for suffix, value in (("request", request), ("receipt", evidence)):
            (output / (case + "." + suffix + ".json")).write_text(json.dumps(value, indent=2) + "\n")
        frozen.append({**selection, "paths": paths,
                       "request_sha256": _digest((output / (case + ".request.json")).read_bytes()),
                       "receipt_sha256": _digest((output / (case + ".receipt.json")).read_bytes())})
        contents[case] = sources
    scope = {"format": FORMAT, "status": "FROZEN_BEFORE_EXECUTION", "cases": frozen,
             "negative_rejection_policy": REJECTION_POLICY,
             "planned_case_count": len(REQUIRED_CASES), "planned_source_count": 3 * len(REQUIRED_CASES),
             "compiler": compiler_identity, "scope_limits": SCOPE_LIMITS,
             "installed_qualification": False, "full_dependency_rebuild": False,
             "import_closure_independently_replayed": False, "aggregate_provider_admission": False,
             "independent_review": False, "release_authorized": False}
    (output / "scope.json").write_text(json.dumps(scope, indent=2) + "\n")
    return scope, contents


def _compile_file(repo: Path, output: Path, path: Path, source: bytes,
                  compiler: Path, compiler_sha256: str, environment: dict, timeout: int, role: str):
    """Retain literal launch/return bytes; no negative classification occurs here."""
    start = time.monotonic()
    observed = _digest(path.read_bytes())
    if observed != _digest(source) or _digest(compiler.read_bytes()) != compiler_sha256:
        return {"id": path.stem, "status": "SOURCE_BINDING_FAILURE", "exit_code": None,
                "source_sha256": observed, "source_unchanged": False, "elapsed_seconds": 0}, b""
    command = [str(compiler), "-j1", "-M4500", str(path)]
    try:
        proc = subprocess.run(command, cwd=repo, env=environment, capture_output=True, timeout=timeout)
        raw, code, status = proc.stdout + proc.stderr, proc.returncode, "NEGATIVE_EXIT_OBSERVED_UNCLASSIFIED"
    except subprocess.TimeoutExpired as exc:
        raw, code, status = (exc.stdout or b"") + (exc.stderr or b""), None, "TIMEOUT"
    except OSError as exc:
        raw, code, status = str(exc).encode(), None, "INFRASTRUCTURE_FAILURE"
    unchanged = (path.read_bytes() == source and _digest(compiler.read_bytes()) == compiler_sha256)
    if not unchanged:
        status = "SOURCE_BINDING_FAILURE"
    elif role != "negative" and code is not None:
        try:
            text, diagnostics = _diagnostics(raw)
            checked = (code == 0 and not any(d["kind"] == "error" for d in diagnostics) and
                       not _RESOURCE_OR_LOAD.search(text) and not _ELABORATION_FAILURE.search(text) and
                       not re.search(r"declaration uses.*sorry", text, re.I) and
                       _checked_axiom_output(source.decode(), raw))
        except (ValueError, UnicodeError):
            checked = False
        status = "COMPILED" if checked else "PROOF_NOT_COMPILED"
    log = output / (path.stem + ".log")
    log.write_bytes(raw)
    return {"id": path.stem, "role": role, "status": status, "exit_code": code,
            "command": command, "elapsed_seconds": round(time.monotonic() - start, 6),
            "source_sha256": observed, "source_unchanged": unchanged,
            "log": log.name, "log_sha256": _digest(raw)}, raw


def replay(repo: Path, output: Path, compiler: Path, timeout: int = 300):
    repo, output, compiler = repo.resolve(strict=True), output.resolve(), compiler.resolve(strict=True)
    if type(timeout) is not int or not 1 <= timeout <= 1800:
        raise ValueError("timeout must be in 1..1800 seconds")
    version = subprocess.run([str(compiler), "--version"], capture_output=True, check=True,
                             text=True, timeout=15).stdout.strip()
    if "version 4.34.0," not in version:
        raise ValueError("receiving compiler is not the selected Lean 4.34.0 runtime")
    compiler_identity = {"path": str(compiler), "sha256": _digest(compiler.read_bytes()), "version": version}
    packages = sorted((repo / ".lake/packages").iterdir())
    environment = {key: value for key, value in os.environ.items()
                   if not key.startswith(("LEAN", "LAKE", "ELAN")) and
                   key not in ("LD_PRELOAD", "LD_LIBRARY_PATH")}
    environment.update(LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(compiler.parent.parent),
                       PATH=str(compiler.parent) + os.pathsep + os.defpath,
                       LEAN_PATH=os.pathsep.join([
                           str((repo / ".lake/build/lib/lean").resolve()),
                           *(str((p / ".lake/build/lib/lean").resolve()) for p in packages)]))
    scope, contents = freeze_replay_sources(repo, output, compiler_identity=compiler_identity)
    results, classifications = [], []
    def save(status):
        report = {**scope, "status": status, "results": results, "case_classifications": classifications,
                  "environment": {key: environment[key] for key in ("LEAN_NUM_THREADS", "LEAN_SYSROOT", "LEAN_PATH", "PATH")}}
        (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    save("IN_PROGRESS")
    for selected in scope["cases"]:
        case = selected["id"]
        observations = {}
        # A failed positive or failed negation witness stops this case without
        # promoting any negative diagnostic. All 24 sources were already frozen.
        for role in ("positive", "witness", "negative"):
            source = contents[case][role]
            row, raw = _compile_file(repo, output, output / selected["paths"][role], source,
                                     compiler, compiler_identity["sha256"], environment, timeout, role)
            results.append(row)
            observations[role] = row, raw
            ready = row["source_unchanged"] and (role == "negative" or row["status"] == "COMPILED")
            save("IN_PROGRESS" if ready else "FAILED")
            print(row["id"], row["status"], flush=True)
            if not ready:
                print(raw.decode(errors="replace")[-6000:], flush=True)
                return False
        classification = classify_semantic_rejection(case,
            positive_source=contents[case]["positive"], positive_output=observations["positive"][1],
            positive_code=observations["positive"][0]["exit_code"],
            mutant_source=contents[case]["negative"], mutant_output=observations["negative"][1],
            mutant_code=observations["negative"][0]["exit_code"],
            witness_source=contents[case]["witness"], witness_output=observations["witness"][1],
            witness_code=observations["witness"][0]["exit_code"],
            frozen_source_hashes=selected["source_sha256"],
            observed_source_hashes={role: observations[role][0]["source_sha256"] for role in _ROLES})
        classifications.append(classification)
        observations["negative"][0]["status"] = classification["status"]
        save("IN_PROGRESS" if classification["accepted"] else "FAILED")
        print(case, classification["status"], classification["reason"], flush=True)
        if not classification["accepted"]:
            return False
    unchanged = (_digest(compiler.read_bytes()) == compiler_identity["sha256"] and all(
        (output / selected["paths"][role]).read_bytes() == contents[selected["id"]][role]
        for selected in scope["cases"] for role in _ROLES))
    save("PASSED" if unchanged else "SOURCE_BINDING_FAILURE")
    return unchanged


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
