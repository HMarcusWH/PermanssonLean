"""A-01a typed pipeline soundness, strict negatives and source binding."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from native_a01_provenance_v3 import current_source_pins

from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection, INVALID
from test_a04_actual_four_process import check_exact_additive_root, check_research_root

ROOT = Path(__file__).resolve().parents[2]
BASE = "c1cb76182c3a813298c1b870e2bc142d4bfac824"
BASE_ROOT = "0d8843a8c3972403c40c0009bdf4ed284c82b262"
NS = "PermanssonResearch.Composition"
FIX = NS + ".Fixture"
MANIFEST = "research/post_v201/composition/a01a_evidence_manifest.json"
MODULES = [
    "PermanssonResearch/Composition/CapabilityContract.lean",
    "PermanssonResearch/Composition/ContractRefinement.lean",
    "PermanssonResearch/Composition/SemanticCompatibility.lean",
    "PermanssonResearch/Composition/ErrorBudgetComposition.lean",
    "PermanssonResearch/Composition/PipelineSoundness.lean",
    "PermanssonResearch/Composition/CompositionFixtures.lean"
]
DECLS = [
    "PermanssonResearch.Composition.checkedGuarantee",
    "PermanssonResearch.Composition.refinement_sound",
    "PermanssonResearch.Composition.exactLink_sound",
    "PermanssonResearch.Composition.exactLink_transport",
    "PermanssonResearch.Composition.identity_transport",
    "PermanssonResearch.Composition.transport_trans",
    "PermanssonResearch.Composition.metric_budget_add",
    "PermanssonResearch.Composition.abs_budget_add",
    "PermanssonResearch.Composition.product_deficit_budget",
    "PermanssonResearch.Composition.pipeline_no_self_dependency",
    "PermanssonResearch.Composition.pipeline_no_two_cycle",
    "PermanssonResearch.Composition.pipeline_sound",
    "PermanssonResearch.Composition.Fixture.fixture_earlier",
    "PermanssonResearch.Composition.Fixture.fixture_external",
    "PermanssonResearch.Composition.Fixture.fixture_receipts",
    "PermanssonResearch.Composition.Fixture.fixture_sound",
    "PermanssonResearch.Composition.Fixture.fixture_final",
    "PermanssonResearch.Composition.Fixture.wrong_bound_rejected",
    "PermanssonResearch.Composition.Fixture.wrong_subject_rejected",
    "PermanssonResearch.Composition.Fixture.self_edge_rejected",
    "PermanssonResearch.Composition.Fixture.conditional_receipt_valid",
    "PermanssonResearch.Composition.Fixture.missing_premise_rejected",
    "PermanssonResearch.Composition.Fixture.unnormalized_clamp_rejected"
]
NEGATIVES = {
    "false_bound": [
        "|(0 : ℝ)-3| ≤ 1",
        "rw [eq_false wrong_bound_rejected]"
    ],
    "wrong_subject": [
        "ExactLink (boundJudgement 0 (3/2) 2) (boundJudgement 0 3 2)",
        "rw [eq_false wrong_subject_rejected]"
    ],
    "self_edge": [
        "(2 : Fin 3) ∈ fixturePipeline.parents 2",
        "rw [eq_false self_edge_rejected]"
    ],
    "missing_premise": [
        "conditionalContract.guarantee () () ()",
        "rw [eq_false missing_premise_rejected]"
    ],
    "false_clamp": [
        "|(0 : ℝ)-3| ≤ min 1 (2+3)",
        "rw [eq_false unnormalized_clamp_rejected]"
    ]
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def positive_probe():
    return ("import PermanssonResearch.Composition.CompositionFixtures\n"
            + "".join(f"#check @{name}\n#print axioms {name}\n" for name in DECLS))


def negative_probe(positive, label):
    statement, rewrite = NEGATIVES[label]
    extra = ("\nopen PermanssonResearch.Composition\n"
             f"open {FIX}\n"
             f"namespace {FIX}.Negative\n"
             f"theorem reject_{label} : {statement} := by\n"
             + (f"  {rewrite}\n" if rewrite else "")
             + "  norm_num\n"
             f"end {FIX}.Negative\n")
    lines = extra.splitlines()
    start = next(i for i,l in enumerate(lines) if l.startswith("theorem reject_"))
    end = next(i for i,l in enumerate(lines) if l.startswith("  norm_num"))
    return positive + extra, (len(positive.splitlines())+1+start,
                             len(positive.splitlines())+1+end)


def run_audit(root, output_dir, timeout=600):
    root, out = Path(root).resolve(), Path(output_dir).resolve()
    require(root != out and root not in out.parents, "output must be outside source")
    out.mkdir(parents=True, exist_ok=False)
    report = {"scope": "A01A_TYPED_COMPOSITION_FOUNDATION", "status": "RUNNING",
              "independent_acceptance": False, "authenticated_ci_receipt": False,
              "executions": {}, "negative_controls": {}, "sources": {}}

    def save():
        (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")

    def git(*args):
        return subprocess.check_output(["git","--no-replace-objects","-C",str(root),*args],
                                       timeout=60)

    def execute(label,args):
        try:
            run = subprocess.run(args,cwd=root,capture_output=True,timeout=timeout)
        except (OSError,subprocess.TimeoutExpired) as exc:
            raw=str(exc).encode("utf-8")
            (out/(label+".out")).write_bytes(raw)
            report["executions"][label]={"command":args,"returncode":None,
                                          "log_sha256":digest(raw),"status":"INVALID_ENVIRONMENT"}
            save()
            raise
        raw=run.stdout+b"\n"+run.stderr
        (out/(label+".out")).write_bytes(raw)
        report["executions"][label]={"command":args,"returncode":run.returncode,
                                      "log_sha256":digest(raw)}
        save()
        return run.returncode,raw.decode("utf-8",errors="replace")

    try:
        require(not git("status","--porcelain=v1","--untracked-files=all").strip(),
                "dirty source checkout")
        report["head"]=git("rev-parse","HEAD").decode().strip()
        report["tree"]=git("rev-parse","HEAD^{tree}").decode().strip()
        report["ci_context_unverified"]={k:os.environ.get(k) for k in
            ("GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_JOB")}
        manifest=json.loads((root/MANIFEST).read_bytes())
        require(manifest["baseline"]==BASE and manifest["declarations"]==list(DECLS)
                and manifest["negative_controls"]==list(NEGATIVES), "manifest contract changed")
        require(set(manifest["modules"])==set(MODULES), "module inventory mismatch")
        expected=dict(manifest["protected_provider_blobs"])
        expected.update(manifest["modules"])
        expected.update(manifest["fixture_and_test_blobs"])
        expected["verification/research/test_pipeline_soundness_lean.py"]=manifest["compiler_driver_blob"]
        expected = current_source_pins(git, MANIFEST, expected, report)
        paths=list(expected)+[MANIFEST,"PermanssonResearch.lean"]
        for path in paths:
            raw=(root/path).read_bytes()
            require(raw==git("show","HEAD:"+path),"non-Git bytes: "+path)
            blob=git("rev-parse","HEAD:"+path).decode().strip()
            require(path not in expected or blob==expected[path],"source blob mismatch: "+path)
            report["sources"][path]={"git_blob":blob,"sha256":digest(raw)}
        require((root/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.34.0",
                "wrong Lean pin")
        lock=json.loads((root/"lake-manifest.json").read_bytes())
        require(any(p.get("name")=="mathlib" and p.get("rev")=="5ed2965256430c3649e86755f9576b54eca72435"
                    for p in lock["packages"]),"wrong mathlib pin")
        git("merge-base","--is-ancestor",BASE,"HEAD")
        require(git("rev-parse",BASE+":PermanssonResearch.lean").decode().strip()==BASE_ROOT,
                "wrong historical root")
        def research_paths(rev):
            raw=git("ls-tree","-r","-z","--name-only",rev,"--","PermanssonResearch/")
            return {p.decode("utf-8","strict") for p in raw.split(b"\0") if p.endswith(b".lean")}
        before,after=research_paths(BASE),research_paths("HEAD")
        require(before <= after and set(MODULES) <= after-before,"research source inventory")
        additions={("import "+p.removesuffix(".lean").replace("/",".")+"\n").encode()
                   for p in after-before}
        current=(root/"PermanssonResearch.lean").read_bytes()
        require(check_exact_additive_root(current,git("show",BASE+":PermanssonResearch.lean"),additions)
                == len(additions),"root is not exactly additive")
        require(check_research_root(current.decode("utf-8"),
                {p.removesuffix(".lean").replace("/",".") for p in after})==len(after),
                "research import coverage")
        cmd=["lake","env","lean"]
        code,log=execute("compiler_version",cmd+["--version"])
        require(code==0 and "version 4.34.0," in log,"wrong measured compiler")
        for module in MODULES:
            code,log=execute(Path(module).stem,cmd+[str(root/module)])
            require(code==0 and not INVALID.search(log),"module failed: "+module+"\n"+log[-3000:])
        positive=positive_probe()
        pos=out/"CompositionPositive.lean"
        pos.write_bytes(positive.encode("utf-8"))
        report["positive_probe_sha256"]=digest(pos.read_bytes())
        code,log=execute("positive",cmd+[str(pos)])
        require(code==0 and not INVALID.search(log),"positive audit failed: "+log[-3000:])
        report["axioms"]=check_axioms(log,DECLS)
        report["positive_type_and_axiom_output"]=log
        for label in NEGATIVES:
            candidate,span=negative_probe(positive,label)
            require(candidate.startswith(positive),"positive source changed")
            neg=out/(label+".lean")
            neg.write_bytes(candidate.encode("utf-8"))
            code,log=execute(label,cmd+[str(neg)])
            accepted=semantic_rejection(code,log,span,neg)
            report["negative_controls"][label]={"span":span,"probe_sha256":digest(neg.read_bytes()),
                "status":"EXPECTED_MATHEMATICAL_REJECTION" if accepted else "INVALID_REJECTION",
                "diagnostic":log[-1800:]}
            require(accepted,"not the designated semantic rejection: "+label+"\n"+log[-1800:])
        require(git("rev-parse","HEAD").decode().strip()==report["head"],"head moved")
        require(all(digest((root/p).read_bytes())==v["sha256"]
                    for p,v in report["sources"].items()),"source bytes changed")
        require(not git("status","--porcelain=v1","--untracked-files=all").strip(),
                "checkout changed")
        report["status"]="PASS_CANDIDATE_EXECUTION"
        return report
    except Exception as exc:
        report.update(status="FAIL",error=str(exc))
        raise
    finally:
        save()
        print("A01A_COMPOSITION_CANDIDATE "+json.dumps(report,sort_keys=True),flush=True)


class CompositionLean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(DECLS),23)
        self.assertEqual(len(NEGATIVES),5)
        for label in NEGATIVES:
            positive=positive_probe()
            neg,(lo,hi)=negative_probe(positive,label)
            self.assertTrue(neg.startswith(positive))
            self.assertTrue(neg.splitlines()[lo-1].startswith("theorem reject_"))
            self.assertEqual(neg.splitlines()[hi-1],"  norm_num")

    def test_live_composition(self):
        timeout=int(os.environ.get("PERMANSSON_A01A_CHECK_TIMEOUT","600"))
        parent=Path(tempfile.mkdtemp(prefix="permansson-a01a-",dir=os.environ.get("RUNNER_TEMP")))
        report=run_audit(ROOT,parent/"candidate",timeout)
        self.assertEqual(report["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(report["axioms"]),set(DECLS))
        self.assertEqual(set(report["negative_controls"]),set(NEGATIVES))


if __name__=="__main__":
    unittest.main()
