"""Source-bound R3 candidate compiler replay and exact semantic negatives."""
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
from test_composition_providers_lean import failure_frames, compiler_summary, GENERATED_DECLS
from test_composition_property_budget import make_request
from verification.research.composition.property_budget_executor import execute_property_budget
from verification.research.composition.property_budget_emit import emit_property_budget_source, MODULE, NAMES

ROOT=Path(__file__).resolve().parents[2]
BASE="8b2983c1bf140ec27aad550b09b294aae6f45e60"
BASE_TREE="e8a4f9025742c271b5a9eea4ee3184c71f69f71a"
BASE_ROOT="61a832ee0bb77d750110ef284c794e665dc89e62"
MANIFEST="research/post_v201/composition/a01c1_evidence_manifest.json"
DRIVER="verification/research/test_composition_property_budget_lean.py"
MODULE_PATH="PermanssonResearch/Composition/PrefixPropertyBudget.lean"
DECLS=[
    "PermanssonResearch.Composition.checkPropertyTables_sound",
    "PermanssonResearch.Composition.intervened_prefix_value",
    "PermanssonResearch.Composition.prefix_property_tv_bound",
    "PermanssonResearch.Composition.checked_property_tables",
    "PermanssonResearch.Composition.checked_property_budgets",
    "PermanssonResearch.Composition.property_budget_after_pipeline",
    "PermanssonResearch.ApplicationBridge.QuantitativeReceipt.realized_uniformTV",
    "PermanssonResearch.ConstitutiveQuasi.finitePathExpectation_abs_le_geometric",
    "PermanssonResearch.Composition.checked_bound_prefix",
    "PermanssonResearch.ApplicationBridge.FiniteScoreReceipt.intervened_value",
    "PermanssonResearch.ApplicationBridge.CQ1TransportReceipt.geometricTVEnvelope_cast",
]
GEN_DECLS=GENERATED_DECLS+[MODULE+"."+n for n in NAMES]
NEGATIVES={
    "region_not_property":"checkPropertyTables payload { propertyTables with originalBase := baseTable }",
    "wrong_role_table":"checkPropertyTables payload { propertyTables with approximateBase := propertyTables.approximateTreated }",
    "wrong_time_table":"checkPropertyTables payload { propertyTables with approximateBase := fun _ y => propertyTables.approximateBase 0 y }",
    "swapped_tv_budget":"checkTransport matrix0 matrix1 approxMatrix0 approxMatrix1 subject.horizon subject.kappa payload.receipt.deltaJ payload.receipt.delta0",
}

def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def negative_probe(positive,label):
    require(positive.endswith("\n"),"positive source newline missing")
    expr=NEGATIVES[label]
    extra=("\nnamespace "+MODULE+".Negative\n"
           "open PermanssonResearch.Composition\n"
           "open PermanssonResearch.Composition.ReifiedFiniteProvider\n"
           "open "+MODULE+"\n"
           "open PermanssonResearch.ApplicationBridge.CQ1TransportReceipt\n"
           f"theorem reject_{label} : {expr} = true := by\n"
           f"  have hf : {expr} = false := by decide +kernel\n"
           "  rw [hf]\n"
           "  clear hf\n"
           "  norm_num\n"
           "end "+MODULE+".Negative\n")
    off=len(positive.splitlines())
    lines=extra.splitlines()
    start=off+1+next(i for i,l in enumerate(lines) if l.startswith("theorem reject_"))
    end=off+1+next(i for i,l in enumerate(lines) if l.startswith("  norm_num"))
    return positive+extra,(start,end)

def run_audit(root,output,timeout=600):
    root,out=Path(root).resolve(),Path(output).resolve()
    require(root!=out and root not in out.parents,"output inside source")
    out.mkdir(parents=True,exist_ok=False)
    report={"scope":"A01C1_R3_FINITE_PREFIX_PROPERTY_TV","status":"RUNNING",
            "independent_acceptance":False,"authenticated_ci_receipt":False,
            "sources":{},"executions":{},"negative_controls":{}}

    def git(*args):
        return subprocess.check_output(["git","--no-replace-objects","-C",str(root),*args],timeout=60)

    def save():
        (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")

    def recover(label,path):
        if path.is_file():
            for frame in failure_frames(label,path.read_bytes()):
                print("A01C1_FAILURE_BYTES "+json.dumps(frame,sort_keys=True),flush=True)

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
            axioms=check_axioms(log,names)
            report[label+"_axioms"]=axioms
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
        require(MODULE_PATH in manifest["source_blobs"],"missing R3 module")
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
        require(before<=after and MODULE_PATH in after-before,"research inventory mismatch")
        additions={("import "+p.removesuffix(".lean").replace("/",".")+"\n").encode() for p in after-before}
        current=(root/"PermanssonResearch.lean").read_bytes()
        require(check_exact_additive_root(current,git("show",BASE+":PermanssonResearch.lean"),additions)
                ==len(additions),"root is not exactly additive")
        require(check_research_root(current.decode("utf-8"),
                {p.removesuffix(".lean").replace("/",".") for p in after})==len(after),"root import coverage")
        code,log=execute("compiler_version",["lake","env","lean","--version"])
        require(code==0 and "version 4.34.0," in log,"wrong measured compiler")
        code,log=execute("module",["lake","env","lean",str(root/MODULE_PATH)])
        require(code==0 and not INVALID.search(log),"R3 module failed: "+compiler_summary(log))
        static=out/"PropertyBudgetStatic.lean"
        static.write_bytes(("import PermanssonResearch.Composition.PrefixPropertyBudget\n"+
              "".join(f"#check @{n}\n#print axioms {n}\n" for n in DECLS)).encode("utf-8"))
        positive("static",static,DECLS)
        raw=make_request()
        wire,checked=execute_property_budget(raw)
        source,meta=emit_property_budget_source(raw,wire)
        require(checked["status"]=="VERIFIED_EXACT_RATIONAL_CANDIDATE"
                and meta["lean_status"]=="NOT_EXECUTED" and meta["theorem_qualified_names"]==GEN_DECLS
                and meta["request_bytes_sha256"]==digest(raw)
                and meta["receipt_bytes_sha256"]==digest(wire)
                and meta["checked_receipt_sha256"]==checked["receipt_sha256"]
                and meta["source_sha256"]==digest(source.encode("utf-8")),"generated source identity mismatch")
        generated=out/"ReifiedPropertyBudget.lean"
        generated.write_bytes(source.encode("utf-8"))
        (out/"generated_request.json").write_bytes(raw)
        (out/"generated_candidate_receipt.json").write_bytes(wire)
        report["generated_source_metadata"]=meta
        save()
        positive("generated",generated,GEN_DECLS)
        for label in NEGATIVES:
            candidate,span=negative_probe(source,label)
            require(candidate.startswith(source),"positive generated source changed")
            neg=out/(label+".lean")
            neg.write_bytes(candidate.encode("utf-8"))
            code,log=execute(label,["lake","env","lean",str(neg)],neg)
            ok=semantic_rejection(code,log,span,neg)
            # Even a correct false-goal diagnostic must not coexist with a
            # changed/forbidden positive axiom inventory.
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
        print("A01C1_PROPERTY_BUDGET_CANDIDATE "+json.dumps(report,sort_keys=True),flush=True)

class PrefixPropertyBudgetLean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(DECLS),11)
        self.assertEqual(len(GEN_DECLS),14)
        self.assertEqual(len(GEN_DECLS),len(set(GEN_DECLS)))
        self.assertEqual(len(NEGATIVES),4)
        positive="import PermanssonResearch.Composition.PrefixPropertyBudget\n\n"
        for label in NEGATIVES:
            neg,(lo,hi)=negative_probe(positive,label)
            self.assertTrue(neg.startswith(positive))
            ls=neg.splitlines()
            self.assertEqual(ls[lo-1],f"theorem reject_{label} : {NEGATIVES[label]} = true := by")
            self.assertEqual(ls[lo:hi],[f"  have hf : {NEGATIVES[label]} = false := by decide +kernel",
                                       "  rw [hf]","  clear hf","  norm_num"])

    def test_live_property_budget(self):
        parent=Path(tempfile.mkdtemp(prefix="permansson-a01c1-",dir=os.environ.get("RUNNER_TEMP")))
        report=run_audit(ROOT,parent/"candidate",int(os.environ.get("PERMANSSON_A01C1_CHECK_TIMEOUT","600")))
        self.assertEqual(report["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(report["static_axioms"]),set(DECLS))
        self.assertEqual(set(report["generated_axioms"]),set(GEN_DECLS))
        self.assertEqual(set(report["negative_controls"]),set(NEGATIVES))

if __name__=="__main__":
    unittest.main()
