"""Export every kernel theorem and its elaborated type in the selected modules.

The local report records measured evidence. It does not grant release or
independent authority. The PR workflow binds its own checkout and event.
"""
import argparse
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

from next_integration_inventory import BASE, ROOT, SCOPE, lean_code, require, verify_context, verify_protected
from verification.integrity.git_objects import GitRepo
from assurance_qualification import run_tests, required_command, source as clean_source

PREFIX = "PERMANSSON_KERNEL_RECORD "
APPROVED_AXIOMS = {"propext","Classical.choice","Quot.sound"}


def verify_module_scope(repo, head, modules):
    """Cover every newly added research module and check the root imports each one."""
    def names(commit):
        raw = repo.run("ls-tree", "-r", "--name-only", "-z", commit, "PermanssonResearch")
        return {p.decode()[:-5].replace("/", ".") for p in raw.split(b"\0") if p.endswith(b".lean")}

    present = names(head)
    expected = present - names(BASE)
    require(expected == set(modules) and len(modules) == len(expected), "new module inventory differs")
    root = lean_code(repo.run("show", head + ":PermanssonResearch.lean").decode())
    imports = {line.split()[1] for line in root.splitlines() if line.startswith("import ")}
    require(present <= imports, "research root omits modules: " + repr(present - imports))


def probe(modules):
    imports = "\n".join(f"import {m}" for m in modules)
    ids = ", ".join(json.dumps(m) for m in modules)
    return f"""import Lean
{imports}
open Lean Elab Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[{ids}]
  for mod in wanted do
    let some idx := env.getModuleIdx? mod.toName | throwError "imported module missing"
    let declarations := env.header.moduleData[idx.toNat]!.constants
    for info in declarations do
      unless info matches .thmInfo _ do continue
      let nm := info.name
      unless env.getModuleIdxFor? nm == some idx do continue
      let ax ← collectAxioms nm
      let data := Json.mkObj [("module",toJson mod),("theorem",toJson nm.toString),
        ("universes",toJson (reprStr info.levelParams)),("type",toJson (reprStr info.type)),
        ("axioms",toJson (ax.map Name.toString))]
      IO.println ("{PREFIX}" ++ data.compress)
"""


def type_digests(records):
    """Fingerprint every kernel declaration, including its type, universe parameters and axioms."""
    by_module = {}
    for record in sorted(records, key=lambda row: (row["module"], row["theorem"])):
        normalized = [record["theorem"], record["universes"], record["type"], sorted(record["axioms"])]
        by_module.setdefault(record["module"], []).append(normalized)
    return {
        module: {"declarations": len(rows), "sha256": sha256(
            json.dumps(rows, separators=(",", ":"), ensure_ascii=False).encode()).hexdigest()}
        for module, rows in by_module.items()
    }


def check_records(records, modules, expected=None):
    present, names = set(), set()
    for row in records:
        require(row["module"] in modules and row["theorem"] not in names and bool(row["type"]),
                "missing or duplicated elaborated type: " + row["module"] + " " + row["theorem"])
        require(set(row["axioms"]) <= APPROVED_AXIOMS,
                "unexpected transitive axiom in " + row["theorem"])
        present.add(row["module"])
        names.add(row["theorem"])
    require(present == set(modules), "module has no elaborated theorem: " + repr(set(modules)-present))
    if expected is not None:
        require(type_digests(records) == expected, "the elaborated kernel types differ from the frozen source")
    return sorted(records, key=lambda row: (row["module"], row["theorem"]))


def export_types(modules, expected=None):
    with tempfile.TemporaryDirectory(dir=ROOT/".lake",prefix="integration-types-") as work:
        source=Path(work)/"Inventory.lean"
        source.write_text(probe(modules))
        with tempfile.TemporaryFile() as logs:
            result = subprocess.run(["lake","env","lean",str(source)],cwd=ROOT,stdout=logs,
                                    stderr=subprocess.STDOUT,timeout=1800)
            logs.seek(0)
            if result.returncode:
                raise ValueError("type probe failed: "+logs.read(4096).decode(errors="replace"))
            records = [json.loads(line[len(PREFIX):]) for line in logs if line.startswith(PREFIX.encode())]
    return check_records(records, modules, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--head",required=True)
    parser.add_argument("--tree",required=True)
    parser.add_argument("--output",required=True,type=Path)
    args = parser.parse_args()
    scope = json.loads((SCOPE/"qualification_scope.v1.json").read_text())
    baseline = json.loads((SCOPE/"source_baseline.v1.json").read_text())
    repo = GitRepo(ROOT)
    try:
        ctx = clean_source(repo)
        verify_context(ctx,args.head,args.tree)
        verify_protected(repo,args.head,baseline)
        require(not repo.run("status","--porcelain","--untracked-files=all"),"dirty qualification source")
        modules = scope["theorem_modules"]
        verify_module_scope(repo, args.head, modules)
        logs = {target:required_command(["lake","build",target]) for target in ("PermanssonLean","PermanssonResearch")}
        records = export_types(modules, scope["kernel_fingerprints"])
        observed = run_tests(scope["focused_tests"])
        require(repo.run("rev-parse","HEAD").decode().strip()==args.head and
                not repo.run("status","--porcelain","--untracked-files=all"),"source changed during qualification")
        data = {"format":"Permansson.Research.GeneralizedEvidence.v1","source":asdict(ctx),
                "scope_sha256":sha256((SCOPE/"qualification_scope.v1.json").read_bytes()).hexdigest(),
                "builds":logs,"kernel_records":records,"executed":observed,
                "mode":"focused_evidence","release_authority":False,"independent_acceptance":False}
        with args.output.open("x",encoding="utf-8") as dest:
            json.dump(data,dest,sort_keys=True)
    finally:
        repo.close()


if __name__=="__main__":
    main()
