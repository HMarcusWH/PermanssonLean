"""Execute the complete 259-declaration historical type/axiom export.

This is a receiver-owned local execution route, not a transcript importer.
It freshly compiles all 137 owning modules, reuses the existing closed-import
and pinned-compiler verifier, runs the exact historical probe twice against
the measured objects, and retains each failure. Independent review, hosted
provenance and release remain separate decisions.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import traceback

from verification.research import historical_case_dossier_v2 as h
from verification.research import unified_integration_qualification as q
from verification.research.xcomp.closure_audit_v2 import loaded_closure

IMPORT_PREFIX = "PERMANSSON_HISTORICAL_IMPORTS "


def _targets(dossier):
    return {(row["source"][:-5].replace("/", "."), row["declaration"]): row["source_sha256"]
            for case in dossier["cases"] for row in case["historical_required_declarations"]}


def probe(dossier):
    # The general kernel inventory contains theorems only. Also check the
    # actual owner of each selected definition and structure in this environment.
    pairs = ", ".join(f"({json.dumps(owner)}, {json.dumps(name)})"
                      for owner, name in sorted(_targets(dossier)))
    return h.make_type_probe(dossier) + (
        "\nopen Lean Elab Command\n"
        "run_cmd do\n"
        "  let env ← getEnv\n"
        f"  let targets : Array (String × String) := #[{pairs}]\n"
        "  for (owner, decl) in targets do\n"
        '    let some idx := env.getModuleIdx? owner.toName | throwError "historical owner missing"\n'
        "    unless env.getModuleIdxFor? decl.toName == some idx do\n"
        '      throwError "historical declaration owner differs: {decl}"\n'
        '  IO.println ("' + IMPORT_PREFIX + '" ++ '
        "(toJson (env.header.moduleNames.map Name.toString)).compress)\n"
    )


def parse_observation(raw, dossier):
    """Strictly parse bytes; this helper alone does not establish execution."""
    h.need(type(raw) is bytes and len(raw) <= 20_000_000, "unbounded observation")
    lines = raw.splitlines(keepends=True)
    h.need(lines and lines[-1].startswith(IMPORT_PREFIX.encode()),
           "missing final compiler import inventory")
    h.need(sum(line.startswith(IMPORT_PREFIX.encode()) for line in lines) == 1,
           "duplicate compiler import inventory")
    names = h.read_json(lines[-1][len(IMPORT_PREFIX):])
    h.need(type(names) is list and names and
           all(type(name) is str and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name)
               for name in names) and len(names) == len(set(names)),
           "invalid actual compiler module inventory")
    h.need({owner for owner, _ in _targets(dossier)} <= set(names), "historical owner missing from imports")
    parsed = h.parse_type_transcript(b"".join(lines[:-1]), dossier)
    return parsed, names


def _bind_compilation(targets, compiled, imports, parsed):
    # The inventory probe explicitly imports Lean as well as the owners.
    # The display probe imports just the owners, so its closure may be smaller.
    fresh = compiled["fresh_source_compilations"]
    pins = {owner: pin for (owner, _), pin in targets.items()}
    h.need(set(fresh) == set(pins) <= imports.keys(), "fresh historical owner inventory differs")
    h.need(all(compiled["closure"].get(name) == row for name, row in imports.items()),
           "historical imports differ from compiled objects")
    for owner, pin in pins.items():
        h.need(fresh[owner]["source_sha256"] == pin and imports[owner]["root"] == "fresh" and
               imports[owner]["files"][".olean"] == fresh[owner]["object_sha256"],
               "historical source or freshly compiled object differs: " + owner)
    displayed = {r["declaration"]: (r["source"][:-5].replace("/", "."), r["transitive_axioms"])
                 for r in parsed["declarations"]}
    h.need({(owner, name) for name, (owner, _) in displayed.items()} == set(targets),
           "historical display targets differ from selected declarations")
    for row in compiled["records"]:
        if row["theorem"] in displayed:
            h.need(displayed[row["theorem"]] == (row["module"], sorted(row["axioms"])),
                   "historical theorem owner or axioms differ: " + row["theorem"])


def _checked_log(source, pin, log, command):
    raw = log.read_bytes()
    h.need(q.digest(source) == pin and h.digest(raw) == command["log_sha256"],
           "historical probe source or log changed")
    return raw


def write(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n")
    temporary.replace(path)


def execute(*, head, tree, compiler, compiler_sha256, output):
    root = q.ROOT
    output = Path(output).absolute()
    h.need(not output.exists() and not output.resolve().is_relative_to(root.resolve()),
           "new detached output directory required")
    source = q.clean_source(root, head, tree)
    compiler = Path(compiler).resolve(strict=True)
    h.need(h.SHA256.fullmatch(compiler_sha256) is not None and
           q.digest(compiler) == compiler_sha256, "compiler digest differs from explicit selection")
    dossier = h.build_dossier(root)
    h.validate_dossier(h.read_json((root / h.CROSSWALK).read_bytes()), root)
    targets = _targets(dossier)
    modules = sorted({owner for owner, _ in targets})
    h.need(len(targets) == 259 and len(modules) == 137, "historical target inventory differs")
    runtime = q.runtime_context(compiler, head, tree)
    output.mkdir(parents=True)
    report = {
        "format": "Permansson.HistoricalCaseExecution.v2",
        "status": "RUNNING_INCOMPLETE", "source": source,
        "compiler_sha256": compiler_sha256, "runtime": runtime,
        "case_count": 56, "required_declarations": 259,
        "owning_modules": modules, "dossier_sha256": h.object_digest(dossier),
        "local_kernel_execution_observed": False,
        "hosted_execution_authenticated": False,
        "independent_case_acceptance": False, "release_authorized": False,
        "observations": [],
    }
    write(output / "report.json", report)
    try:
        # All owning source modules are recompiled. The wider imported closure
        # remains explicitly identified precompiled dependency evidence.
        compiled = q.replay_compiled_scope(modules, runtime, output / "compiled")
        report["fresh_compilation"] = compiled
        write(output / "report.json", report)
        roots = {role: Path(path) for role, path in runtime["roots"].items()}
        roots["fresh"] = (output / "compiled/objects").resolve(strict=True)
        env = q.runtime_environment(runtime, roots=roots)
        source_probe = output / "HistoricalTypes.lean"
        source_bytes = probe(dossier).encode("utf-8")
        source_probe.write_bytes(source_bytes)
        report["probe_sha256"] = h.digest(source_bytes)
        prior = None
        selected = None
        for phase in ("discovery", "observed"):
            log = output / (phase + ".log")
            h.need(q.digest(source_probe) == report["probe_sha256"], "historical probe source changed")
            command = q.receiving_api()._command(
                compiler, ["--trust=1", "-j1", "-M4500", str(source_probe)],
                root, env, log, timeout=450)
            h.need(command["exit_code"] == 0, "historical compiler export failed: " + phase)
            raw = _checked_log(source_probe, report["probe_sha256"], log, command)
            parsed, names = parse_observation(raw, dossier)
            closure = loaded_closure(names, roots, ("PermanssonLean.", "PermanssonResearch."),
                                     runtime["compiler_banner"], expected=prior, include_ir_signatures=True)
            _bind_compilation(targets, compiled, closure["imports"], parsed)
            if selected is not None:
                h.need(parsed == selected, "types or transitive axioms changed between probes")
            prior, selected = closure["imports"], parsed
            report["observations"].append({
                "phase": phase, "command": command,
                "log_sha256": command["log_sha256"], "compiled_closure_sha256": closure["imports_sha256"],
            })
            write(output / "report.json", report)
        h.need(q.clean_source(root, head, tree) == source, "source changed during export")
        h.need(q.runtime_context(compiler, head, tree) == runtime,
               "compiler or dependency sources changed during export")
        for row in report["observations"]:
            _checked_log(source_probe, report["probe_sha256"], output / (row["phase"] + ".log"), row["command"])
        write(output / "declarations.json", selected)
        write(output / "compiled_closure.json", prior)
        report.update(
            status="LOCAL_KERNEL_EXPORT_OBSERVED_REVIEW_REQUIRED",
            local_kernel_execution_observed=True,
            declarations_sha256=q.digest(output / "declarations.json"),
            compiled_closure_sha256=q.digest(output / "compiled_closure.json"),
            source_correspondence_scope=(
                "ALL_137_OWNING_MODULES_FRESHLY_COMPILED; WIDER_IMPORTS_PINNED_PRECOMPILED_DEPENDENCIES"),
        )
        write(output / "report.json", report)
        return report
    except BaseException as exc:
        report.update(status="FAILED_OR_INTERRUPTED", local_kernel_execution_observed=False,
                      error_type=type(exc).__name__, error=str(exc)[:6000],
                      traceback=traceback.format_exc()[-8000:])
        write(output / "report.json", report)
        raise


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--head", required=True)
    parser.add_argument("--tree", required=True)
    parser.add_argument("--compiler", required=True, type=Path)
    parser.add_argument("--compiler-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    result = execute(head=args.head, tree=args.tree, compiler=args.compiler,
                     compiler_sha256=args.compiler_sha256, output=args.output)
    print(json.dumps({key: result[key] for key in (
        "status", "case_count", "required_declarations", "local_kernel_execution_observed",
        "hosted_execution_authenticated", "independent_case_acceptance", "release_authorized")}))


if __name__ == "__main__":
    main()
