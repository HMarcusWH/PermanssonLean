"""Compile a receiver-generated generalized candidate instance on the selected clean commit."""
import argparse
from dataclasses import asdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT),str(ROOT/"apps/permansson/application-successor/src")]
from application_bridge_replay import audited_axioms, compile_source
from assurance_qualification import source as clean_source, required_command
from next_integration_inventory import require, verify_context
from permansson_app.benchmark_candidate import RECEIPT_LIMIT, read_file
from permansson_app.generalized_candidate import run
from permansson_app.proof.generalized import instance
from permansson_app.strict_json import MAX_BYTES, strict_loads
from pr113_a2_successor_compiler_v2 import check_dependencies, parse_version
from verification.integrity.git_objects import GitRepo


def replay(request_path, receipt_path, head, tree):
    repo = GitRepo(ROOT)
    try:
        source = clean_source(repo)
        verify_context(source, head, tree)
        pins = check_dependencies(ROOT)
        version = subprocess.check_output(["lake","env","lean","--version"], cwd=ROOT, timeout=90)
        parse_version(version.decode())
        # Keep the exact inspected bytes while the numerical consumer and emitter run.
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            request_bytes = read_file(request_path, MAX_BYTES)
            receipt_bytes = read_file(receipt_path, RECEIPT_LIMIT)
            (folder/"request").write_bytes(request_bytes)
            (folder/"receipt").write_bytes(receipt_bytes)
            run(folder/"request", folder/"verified", folder/"receipt")
            checked = strict_loads((folder/"verified").read_bytes(), max_bytes=RECEIPT_LIMIT)
            lean = instance(strict_loads(request_bytes), checked)
        targets = re.findall(r"^import (PermanssonResearch\.[A-Za-z0-9_.]+)$", lean, re.M)
        names = re.findall(r"^namespace ([A-Za-z0-9_.]+)$", lean, re.M)
        prints = re.findall(r"^#print axioms ([A-Za-z0-9_]+)$", lean, re.M)
        require(len(names)==1 and bool(prints) and bool(targets), "incomplete receiving proof instance")
        build_stamp = required_command(["lake","build",*targets])
        code, log = compile_source(lean, "ReceivingInstance.lean")
        require(code==0, "receiving Lean instance rejected: "+log[-2500:])
        axioms = audited_axioms(log,[names[0]+"."+name for name in prints])
        require(source == clean_source(repo) and pins == check_dependencies(ROOT), "source moved during proof execution")
        return {"format":"Permansson.Research.GeneralizedReceivingExecution.v1","mode":"receiving_lean",
                "source":asdict(source), "dependency_revisions":pins, "compiler":version.decode().strip(),
                "capability":checked["capability"], "request_identity":checked["request_identity"],
                "request_bytes_sha256":sha256(request_bytes).hexdigest(),
                "receipt_bytes_sha256":sha256(receipt_bytes).hexdigest(),
                "generated_source_sha256":sha256(lean.encode()).hexdigest(),
                "build_log_sha256":build_stamp, "compiler_log_sha256":sha256(log.encode()).hexdigest(),
                "declaration_axioms":axioms, "release_authorized":False,"independent_acceptance":False}
    finally:
        repo.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request",type=Path)
    parser.add_argument("receipt",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--head",required=True)
    parser.add_argument("--tree",required=True)
    args = parser.parse_args()
    evidence = replay(args.request,args.receipt,args.head,args.tree)
    with args.output.open("x",encoding="utf-8") as out:
        json.dump(evidence,out,indent=2,sort_keys=True)
        out.write("\n")


if __name__ == "__main__":
    main()
