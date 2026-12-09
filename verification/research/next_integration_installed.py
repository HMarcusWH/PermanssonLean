"""Reproduce the candidate distributions and exercise installed wheels with a fresh interpreter.

Run with the locked distribution-builder Python. Supply each target Python explicitly.
The output directory must be new. No dependency is downloaded and no registry is modified.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor"
sys.path.insert(0, str(APP / "scripts"))
from build_distributions import build

RESOURCE = """from importlib.resources import files
import json, sys
from pathlib import Path
d = files("permansson_app").joinpath("data")
assert Path(str(d)).resolve().is_relative_to(Path(sys.prefix).resolve())
if sys.argv[1] in ("r6", "history", "ct_endpoint"):
    print(d.joinpath("generalized_" + sys.argv[1] + ".v1.json").read_text())
elif sys.argv[1] == "evidence":
    catalog = json.loads(d.joinpath("generalized_theorems.v1.json").read_bytes())
    name, spec = next(iter(catalog.items()))
    raw = Path(sys.argv[2]).joinpath(spec["source_path"]).read_text()
    print(json.dumps({"format":"Permansson.Research.GeneralizedCandidateRequest.v1", "capability":"theorem_evidence",
        "mode":"evidence_only", "subject":{"declaration":name, "source_text":raw}}))
elif sys.argv[1] in ("killed", "margin"):
    r = json.loads(d.joinpath("generalized_ct_endpoint.v1.json").read_bytes())
    s = r["subject"]
    if sys.argv[1] == "killed":
        del s["score"]
        s.update(quantity="killed", region=[True,False])
    else:
        s = r["subject"] = {k:s[k] for k in ("profile","clock_rate","time","threshold")}
        s.update(quantity="margin",order=2,reference_margin="1", baseline={"initial_tv":"1/4","tick_tv":"1/3"},
                 intervention={"initial_tv":"1/8","tick_tv":"1/2"})
    print(json.dumps(r))
else:
    s = json.loads(d.joinpath("examples/identified_set_candidate.json").read_text())
    mode = sys.argv[1]
    if mode == "exact":
        s["data"] = {"kind": "exact_law", "rows": {"registered": {"a":"1/2", "b":"1/2"}}}
        s["freeze"] = None
    print(json.dumps({"format":"Permansson.Research.GeneralizedCandidateRequest.v1",
        "capability":"identified_model_set","mode": mode, "subject": s}))
"""


def run(command, cwd):
    env = {k:v for k,v in os.environ.items() if k not in ("PYTHONPATH", "PYTHONHOME")}
    proc = subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=600)
    if proc.returncode:
        raise ValueError(f"{command[1:4]} failed: {proc.stderr[-1600:].decode(errors='replace')}")
    return proc.stdout


def exercise(python, wheel, cwd):
    env = cwd / "venv"
    run([python, "-m", "venv", "--without-pip", env], cwd)
    installed = env / "bin/python"
    run([sys.executable, "-Im", "pip", "--python", installed, "install", "--no-index",
         "--no-deps", "--disable-pip-version-check", wheel], cwd)
    version = run([installed, "-Ic", "import platform; print(platform.python_version())"], cwd).decode().strip()
    rows = {}
    for case in ("r6", "history", "ct_endpoint", "killed", "margin", "conditional", "exact", "evidence"):
        req, receipt, checked = (cwd / (case + ext) for ext in (".request", ".receipt", ".checked"))
        req.write_bytes(run([installed, "-Ic", RESOURCE, case, ROOT], cwd))
        selector = [installed, "-Im", "permansson_app.generalized_candidate", req]
        first = json.loads(run([*selector, receipt], cwd))
        replay = json.loads(run([*selector, checked, "--verify", receipt], cwd))
        raw = receipt.read_bytes()
        digest = sha256(raw).hexdigest()
        if (raw != checked.read_bytes() or first["verified_prior"] or not replay["verified_prior"]
                or first["receipt_sha256"] != digest or replay["receipt_sha256"] != digest):
            raise ValueError("the installed receipt failed its independent replay")
        rows[case] = {"receipt_sha256": digest, "receipt_bytes": len(raw)}
        if case in ("r6", "history", "ct_endpoint", "killed", "margin"):
            source = cwd / (case + ".lean")
            run([installed, "-Im", "permansson_app.proof.generalized", req, receipt, source], cwd)
            rows[case]["receiving_source_sha256"] = sha256(source.read_bytes()).hexdigest()
    return {"python": version, "cases": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python", type=Path, action="append", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir()
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        first = build(work / "first", sys.executable)
        second = build(work / "second", sys.executable)
        for key in ("wheel", "sdist"):
            if first[key] != second[key]:
                raise ValueError("repeat distribution builds produced different bytes")
        wheel = work / "first" / first["wheel"]["name"]
        rows = []
        for i, interpreter in enumerate(args.python):
            cwd = work / str(i)
            cwd.mkdir()
            rows.append(exercise(interpreter, wheel, cwd))
        if any(row["cases"] != rows[0]["cases"] for row in rows):
            raise ValueError("installed case outputs differ across interpreters")
        report = {"distributions": first, "repeat_builds": 2, "system": platform.system(),
                  "machine": platform.machine(), "installed": rows, "release_authorized": False}
        (args.output / "installed.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
