"""R4b source-bound replay and strict closed-False compiler negatives."""
from __future__ import annotations
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from native_a01_provenance_v3 import current_source_pins

from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection, INVALID
from test_a04_actual_four_process import check_exact_additive_root, check_research_root
from test_composition_providers_lean import failure_frames, compiler_summary
from test_composition_quotient_lean import six_literal_probe
from test_composition_coarse_cq1 import make_request
from permansson_app.identity import canonical_bytes
from verification.research.composition.coarse_cq1_contracts import parse_request
from verification.research.composition.coarse_cq1_executor import execute_coarse_cq1
from verification.research.composition.coarse_cq1_emit import emit_coarse_cq1_source

ROOT=Path(__file__).resolve().parents[2]
BASE="fd29636c7a4da3b5f27e3a0025164f484fc3e286"
BASE_TREE="94af7113dd5e7b59a7e80f08ba130b3cf61d7179"
BASE_ROOT="fcdad23e1bdea84cfdee8f53a777a29a7d66b1cd"
MANIFEST="research/post_v201/composition/a01c2b_evidence_manifest.json"
DRIVER="verification/research/test_composition_coarse_cq1_lean.py"
MODULES=[
    "PermanssonResearch/Composition/CoarseCQ1Binding.lean",
    "PermanssonResearch/Composition/CoarseCQ1Fixtures.lean",
]
DECLS=[
    "PermanssonResearch.Composition.checked_coarse_source_matrices",
    "PermanssonResearch.Composition.checkCoarseCQ1_sound",
    "PermanssonResearch.Composition.checked_realized_pair_cq1",
    "PermanssonResearch.Composition.realized_pair_margin_correspondence",
    "PermanssonResearch.Composition.checked_coarse_cq1_guarantee",
    "PermanssonResearch.Composition.coarse_original_correspondence",
    "PermanssonResearch.Composition.coarse_approximate_correspondence",
    "PermanssonResearch.Composition.coarse_cq1_after_pipeline",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.heldThree",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.coarse_admissible",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.coarse_matrix_checked",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.coarse_checked",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.coarse_composed",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.coarse_eta",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.coarse_wrong_source_rejected",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.coarse_duplicate_witness_rejected",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.coarse_lower_bound_not_attained_rejected",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.coarse_wrong_label_numeric_gate_pass",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.coarse_wrong_label_rejected",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.six_original_correspondence",
    "PermanssonResearch.Composition.CoarseCQ1Fixture.six_approximate_correspondence",
    "PermanssonResearch.ApplicationBridge.FiniteScoreReceipt.checked_finite_constitutive_certificate",
    "PermanssonResearch.Composition.quotient_after_pipeline"
]
FINE_DECLS=[
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_feasibility",
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_primitives",
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_matrices",
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_tables",
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_geometry",
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_margins"
]
COARSE_DECLS=[
    "PermanssonResearch.Composition.ReifiedCoarseCQ1.literal_coarse_feasibility",
    "PermanssonResearch.Composition.ReifiedCoarseCQ1.literal_coarse_primitives",
    "PermanssonResearch.Composition.ReifiedCoarseCQ1.literal_coarse_matrices",
    "PermanssonResearch.Composition.ReifiedCoarseCQ1.literal_coarse_witnesses",
    "PermanssonResearch.Composition.ReifiedCoarseCQ1.literal_margin_and_eta",
    "PermanssonResearch.Composition.ReifiedCoarseCQ1.literal_pair_correspondence"
]
GEN_DECLS=FINE_DECLS+COARSE_DECLS
NEGATIVES={
    "wrong_coarse_source": "checkCoarseCQ1 sixPayload sixQuotient { coarseInputs with treated := coarseSource0 }",
    "duplicate_coarse_start": "checkCoarseCQ1 sixPayload sixQuotient { coarseInputs with secondStart := 0 }",
    "lower_bound_as_margin": "checkCoarseCQ1 sixPayload { sixQuotient with approximateMargin := 299/400 } coarseInputs",
    "dropped_comparison": "checkCoarseCQ1 sixPayload { sixQuotient with comparison := {0} } coarseInputs",
    "foreign_coarse_property": "checkCoarseCQ1 sixPayload { sixQuotient with propertySet := sixQuotient.region } coarseInputs",
    "swapped_coarse_margins": "checkCoarseCQ1 sixPayload { sixQuotient with originalMargin := 1269/1600, approximateMargin := 15/16 } coarseInputs"
}

def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def digest(raw):
    return sha256(raw).hexdigest()

def positive_probe():
    return ("import PermanssonResearch.Composition.CoarseCQ1Fixtures\n"
            +"".join(f"#check @{n}\n#print axioms {n}\n" for n in DECLS))

def negative_probe(positive,label):
    require(positive.endswith("\n"),"positive source newline missing")
    expr=NEGATIVES[label]
    extra=("\nnamespace PermanssonResearch.Composition.CoarseCQ1Fixture.Negative\n"
           "open PermanssonResearch.Composition\n"
           "open PermanssonResearch.Composition.QuotientFixture\n"
           "open PermanssonResearch.Composition.CoarseCQ1Fixture\n"
           "set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n"
           +f"theorem reject_{label} : {expr} = true := by\n"
           f"  have hf : {expr} = false := by decide +kernel\n"
           "  rw [hf]\n"
           "  clear hf\n"
           "  norm_num\n"
           "end PermanssonResearch.Composition.CoarseCQ1Fixture.Negative\n")
    off=len(positive.splitlines())
    lines=extra.splitlines()
    start=off+1+next(i for i,l in enumerate(lines) if l.startswith("theorem reject_"))
    end=off+1+next(i for i,l in enumerate(lines) if l.startswith("  norm_num"))
    return positive+extra,(start,end)

def run_audit(root,output,timeout=600):
    root,out=Path(root).resolve(),Path(output).resolve()
    require(root!=out and root not in out.parents,"output inside source")
    out.mkdir(parents=True,exist_ok=False)
    report={"scope":"A01C2B_R4_COARSE_REALIZED_CQ1","status":"RUNNING",
            "independent_acceptance":False,"authenticated_ci_receipt":False,
            "sources":{},"executions":{},"negative_controls":{}}

    def git(*args):
        return subprocess.check_output(["git","--no-replace-objects","-C",str(root),*args],timeout=60)

    def save():
        (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")

    def recover(label,path):
        if path.is_file():
            for frame in failure_frames(label,path.read_bytes()):
                print("A01C2B_FAILURE_BYTES "+json.dumps(frame,sort_keys=True),flush=True)

    def execute(label,args,source=None):
        output_path=out/(label+".out")
        try:
            r=subprocess.run(args,cwd=root,capture_output=True,timeout=timeout)
            raw=r.stdout+b"\n"+r.stderr
        except (OSError,subprocess.TimeoutExpired) as exc:
            raw=((getattr(exc,"stdout",None) or b"")+b"\n"+
                 (getattr(exc,"stderr",None) or b"")+b"\n"+str(exc).encode("utf-8"))
            output_path.write_bytes(raw)
            report["executions"][label]={"command":args,"returncode":None,
                "log_sha256":digest(raw),"status":"INVALID_ENVIRONMENT"}
            if source is not None:
                recover(label+":source",source)
            recover(label+":log",output_path)
            raise
        output_path.write_bytes(raw)
        report["executions"][label]={"command":args,"returncode":r.returncode,"log_sha256":digest(raw)}
        return r.returncode,raw.decode("utf-8",errors="replace")

    def positive(label,path,names):
        try:
            code,log=execute(label,["lake","env","lean",str(path)],path)
            require(code==0 and not INVALID.search(log),label+" failed: "+compiler_summary(log))
            report[label+"_axioms"]=check_axioms(log,names)
            report[label+"_type_and_axiom_output"]=log
        except Exception:
            recover(label+":source",path)
            recover(label+":log",out/(label+".out"))
            raise

    try:
        require(not git("status","--porcelain=v1","--untracked-files=all").strip(),"dirty source")
        report["head"]=git("rev-parse","HEAD").decode().strip()
        report["tree"]=git("rev-parse","HEAD^{tree}").decode().strip()
        report["ci_context_unverified"]={k:os.environ.get(k) for k in
            ("GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_JOB")}
        manifest=json.loads((root/MANIFEST).read_bytes())
        require(manifest["baseline"]==BASE and manifest["baseline_tree"]==BASE_TREE
                and manifest["declarations"]==DECLS and manifest["generated_declarations"]==GEN_DECLS
                and manifest["negative_controls"]==list(NEGATIVES),"manifest contract changed")
        require(git("rev-parse",BASE+"^{tree}").decode().strip()==BASE_TREE,"foreign baseline")
        git("merge-base","--is-ancestor",BASE,"HEAD")
        protected=manifest["protected_provider_blobs"]
        expected={**protected,**manifest["source_blobs"],DRIVER:manifest["compiler_driver_blob"]}
        expected = current_source_pins(git, MANIFEST, expected, report)
        require(len(expected)==manifest["expected_pinned_sources"],"duplicate/missing pin")
        require(set(MODULES)<=set(manifest["source_blobs"]),"missing R4b modules")
        for path in [*expected,MANIFEST,"PermanssonResearch.lean"]:
            raw=(root/path).read_bytes()
            require(raw==git("show","HEAD:"+path),"non-Git bytes: "+path)
            blob=git("rev-parse","HEAD:"+path).decode().strip()
            require(path not in expected or blob==expected[path],"source blob mismatch: "+path)
            if path in protected:
                require(git("rev-parse",BASE+":"+path).decode().strip()==protected[path],"protected baseline mismatch: "+path)
            report["sources"][path]={"git_blob":blob,"sha256":digest(raw)}
        require(len(report["sources"])==manifest["expected_source_records"],"source records mismatch")
        require((root/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.34.0","wrong Lean pin")
        lock=json.loads((root/"lake-manifest.json").read_bytes())
        require(any(p.get("name")=="mathlib" and p.get("rev")=="5ed2965256430c3649e86755f9576b54eca72435"
                    for p in lock["packages"]),"wrong mathlib pin")
        require(git("rev-parse",BASE+":PermanssonResearch.lean").decode().strip()==BASE_ROOT,"wrong base root")
        def research_paths(rev):
            raw=git("ls-tree","-r","-z","--name-only",rev,"--","PermanssonResearch/")
            return {p.decode("utf-8","strict") for p in raw.split(b"\0") if p.endswith(b".lean")}
        before,after=research_paths(BASE),research_paths("HEAD")
        require(before<=after and set(MODULES)<=after-before,"research inventory mismatch")
        additions={("import "+p.removesuffix(".lean").replace("/",".")+"\n").encode() for p in after-before}
        current=(root/"PermanssonResearch.lean").read_bytes()
        require(check_exact_additive_root(current,git("show",BASE+":PermanssonResearch.lean"),additions)
                ==len(additions),"root is not exactly additive")
        require(check_research_root(current.decode("utf-8"),
                {p.removesuffix(".lean").replace("/",".") for p in after})==len(after),"root import coverage")
        code,log=execute("compiler_version",["lake","env","lean","--version"])
        require(code==0 and "version 4.34.0," in log,"wrong measured compiler")
        for path in MODULES:
            code,log=execute(Path(path).stem,["lake","env","lean",str(root/path)],root/path)
            require(code==0 and not INVALID.search(log),"R4b module failed: "+compiler_summary(log))
        static=out/"CoarseCQ1Static.lean"
        static.write_bytes(positive_probe().encode("utf-8"))
        positive("static",static,DECLS)
        raw=make_request()
        wire,checked=execute_coarse_cq1(raw)
        require(checked["status"]=="VERIFIED_EXACT_RATIONAL_CANDIDATE","independent coarse check")
        _,upraw,_=parse_request(raw)
        upstream=canonical_bytes(json.loads(wire)["upstream_receipt"])
        fine=six_literal_probe(upraw,upstream)
        coarse,meta=emit_coarse_cq1_source(raw,wire)
        require(meta["theorem_qualified_names"]==COARSE_DECLS and meta["lean_status"]=="NOT_EXECUTED"
                and meta["request_bytes_sha256"]==digest(raw) and meta["receipt_bytes_sha256"]==digest(wire)
                and meta["checked_receipt_sha256"]==checked["receipt_sha256"]
                and meta["upstream_request_bytes_sha256"]==digest(upraw)
                and meta["source_sha256"]==digest(coarse.encode("utf-8")),"generated source identity mismatch")
        first,rest=coarse.split("\n",1)
        require(first=="import PermanssonResearch.Composition.CoarseCQ1Fixtures" and
                fine.startswith("import PermanssonResearch.Composition.QuotientCompositionFixtures\n"),
                "fixed import prefix")
        source=first+"\n"+fine+rest
        require(len(source.encode("utf-8"))<=1024*1024,"combined generated source byte limit")
        generated=out/"ReifiedCoarseCQ1.lean"
        generated.write_bytes(source.encode("utf-8"))
        (out/"generated_request.json").write_bytes(raw)
        (out/"generated_candidate_receipt.json").write_bytes(wire)
        report["generated_source_metadata"]={**meta,"coarse_probe_sha256":meta["source_sha256"],
                "upstream_source_sha256":digest(fine.encode("utf-8")),
                "source_sha256":digest(source.encode("utf-8")),"theorem_qualified_names":GEN_DECLS}
        save()
        positive("generated",generated,GEN_DECLS)
        for label in NEGATIVES:
            candidate,span=negative_probe(source,label)
            require(candidate.startswith(source),"positive generated source changed")
            neg=out/(label+".lean")
            neg.write_bytes(candidate.encode("utf-8"))
            code,log=execute(label,["lake","env","lean",str(neg)],neg)
            ok=semantic_rejection(code,log,span,neg)
            try:
                check_axioms(log,GEN_DECLS)
            except ValueError:
                ok=False
            report["negative_controls"][label]={"span":span,"probe_sha256":digest(neg.read_bytes()),
                "status":"EXPECTED_MATHEMATICAL_REJECTION" if ok else "INVALID_REJECTION",
                "diagnostic":log[-1800:]}
            if not ok:
                recover(label+":source",neg)
                recover(label+":log",out/(label+".out"))
                raise RuntimeError(label+" did not produce the designated rejection: "+compiler_summary(log))
        require(git("rev-parse","HEAD").decode().strip()==report["head"],"head moved")
        require(all(digest((root/p).read_bytes())==v["sha256"] for p,v in report["sources"].items()),"source bytes changed")
        require(not git("status","--porcelain=v1","--untracked-files=all").strip(),"checkout changed")
        report["status"]="PASS_CANDIDATE_EXECUTION"
        return report
    except Exception as exc:
        report.update(status="FAIL",error=str(exc))
        raise
    finally:
        save()
        print("A01C2B_COARSE_CQ1_CANDIDATE "+json.dumps(report,sort_keys=True),flush=True)

class CoarseCQ1Lean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(GEN_DECLS),12)
        self.assertEqual(len(GEN_DECLS),len(set(GEN_DECLS)))
        for label in NEGATIVES:
            pos="import PermanssonResearch.Composition.CoarseCQ1Fixtures\n\n"
            neg,(lo,hi)=negative_probe(pos,label)
            self.assertTrue(neg.startswith(pos))
            ls=neg.splitlines()
            self.assertTrue(ls[lo-1].startswith("theorem reject_"+label))
            self.assertEqual(ls[hi-2:hi],["  clear hf","  norm_num"])

    def test_live_coarse_cq1(self):
        parent=Path(tempfile.mkdtemp(prefix="permansson-a01c2b-",dir=os.environ.get("RUNNER_TEMP")))
        report=run_audit(ROOT,parent/"candidate",int(os.environ.get("PERMANSSON_A01C2B_CHECK_TIMEOUT","600")))
        self.assertEqual(report["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(report["static_axioms"]),set(DECLS))
        self.assertEqual(set(report["generated_axioms"]),set(GEN_DECLS))
        self.assertEqual(set(report["negative_controls"]),set(NEGATIVES))

if __name__=="__main__":
    unittest.main()
