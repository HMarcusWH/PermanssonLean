"""Source-bound R4c compiler candidate, exact declared positive and negative checks.

The whole research root is built by the existing required workflow. This
driver additionally checks named types/axioms, generated literal receipt
source, and strict semantic mutants; no independent approval is inferred.
"""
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
from test_composition_approx_quotient import fixture
from permansson_app.identity import canonical_bytes
from verification.research.composition.approx_quotient_contracts import parse_request
from verification.research.composition.approx_quotient_executor import execute_approximate_quotient
from verification.research.composition.approx_quotient_emit import emit_approximate_quotient_source

ROOT=Path(__file__).resolve().parents[2]
BASE="e00512c499fd91fad0135df8784058e3b15a508c"
BASE_TREE="fc9dcc86f812574deebd579a5f15cd2904ec66bb"
MANIFEST="research/post_v201/composition/a01c2c_evidence_manifest.json"
DRIVER="verification/research/test_composition_approx_quotient_lean.py"
MODULES=[
    "PermanssonResearch/Composition/ApproxQuotientBinding.lean",
    "PermanssonResearch/Composition/ApproxQuotientFixtures.lean",
    "PermanssonResearch/Composition/ApproxQuotientComposition.lean",
    "PermanssonResearch/Composition/ApproxCompositionFixtures.lean",
]
NS="PermanssonResearch.Composition."
FNS=NS+"ApproxCompositionFixture."
RNS=NS+"ApproxQuotientFixture."
GNS=NS+"ReifiedApproximateQuotient."
DECLS=[NS+n for n in (
    "checkApproxRole_sound","fiberMass_sum","projected_kernel_real",
    "realized_projected_eventTV_le","checked_quotient_defect","checked_projected_prefix_tv",
    "prefixSet_preimage_projection","prefixLaw_real_value","checked_projected_property_bound",
    "quotient_three_edge_budget","checkApproxComposition_sound",
    "checked_approx_role_guarantee","finite_minimum_abs_le","finite_effect_approx_bound",
    "checked_approx_pair","prefix_value_diff_le_one","checked_approx_composition",
    "approx_quotient_after_pipeline","checked_approx_coarse_original","checked_approx_coarse_approximate",
    "realized_margin_eq_of_finite_minimum","realized_pair_margin_budget_of_minima","checked_realized_pair_margin_budget")]
DECLS += [RNS+n for n in ("original_defect_checked","original_zero_defect_rejected",
    "original_small_defect_rejected","original_typed_prefix_budget","nonlumpable_checked",
    "nonlumpable_not_exact","nonlumpable_wrong_zero","nonlumpable_second_row",
    "nonlumpable_actual_prefix","nonlumpable_exact_values")]
DECLS += [FNS+n for n in ("approx_original","approx_approximate","approx_coarse_admissible",
    "approx_composition_checked","approx_composed","approx_original_margin_budget",
    "approx_retained_coarse_lower","approx_not_exact","approx_four_lumpable_rejected",
    "approx_wrong_treatment_defect","approx_wrong_minimum","approx_wrong_comparison",
    "approx_wrong_source","approx_wrong_witness","coarse_original_checked",
    "coarse_approximate_checked","coarse_original_certificate","coarse_approximate_certificate",
    "approx_wrong_label_numeric_gate_pass","approx_wrong_label_rejected",
    "fine_original_certificate","fine_approximate_certificate",
    "actual_original_margin_correspondence","actual_approximate_margin_correspondence")]
GEN_DECLS=[GNS+n for n in ("literal_fine_feasibility","literal_coarse_feasibility",
    "literal_primitives","literal_matrices","literal_geometry","literal_role_defects",
    "literal_prefix_tables","literal_effects","literal_margin_budgets","literal_composition",
    "literal_coarse_original","literal_coarse_approximate",
    "literal_actual_original_margin","literal_actual_approximate_margin")]
NEGATIVES={
    "wrong_treatment_defect":"checkApproxComposition approxPayload { approxData with defectJ := 0 } approxCoarseInputs",
    "wrong_approximate_defect":"checkApproxComposition approxPayload { approxData with defectAJ := 0 } approxCoarseInputs",
    "lower_bound_as_minimum":"checkApproxComposition approxPayload { approxData with coarseApproximateMargin := 51/200 } approxCoarseInputs",
    "dropped_comparison":"checkApproxComposition approxPayload { approxData with geometry := { approxGeometry with comparison := {0} } } approxCoarseInputs",
    "wrong_coarse_source":"checkApproxComposition approxPayload approxData { approxCoarseInputs with treated := coarseK0 }",
    "duplicate_coarse_start":"checkApproxComposition approxPayload approxData { approxCoarseInputs with secondStart := 0 }",
    "false_exact_transport":"checkExactQuotient approxPayload approxGeometry",
}

def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def digest(raw):
    return sha256(raw).hexdigest()

def positive_probe():
    return ("import PermanssonResearch.Composition.ApproxCompositionFixtures\n"
            +"".join(f"#check @{n}\n#print axioms {n}\n" for n in DECLS))

def negative_probe(positive,label):
    require(positive.endswith("\n"),"positive source newline missing")
    expr=NEGATIVES[label]
    extra=("\nnamespace PermanssonResearch.Composition.ApproxCompositionFixture.Negative\n"
           "open PermanssonResearch.Composition\n"
           "open PermanssonResearch.Composition.ApproxCompositionFixture\n"
           "set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n"
           +f"theorem reject_{label} : {expr} = true := by\n"
           f"  have hf : {expr} = false := by decide +kernel\n"
           "  rw [hf]\n"
           "  clear hf\n"
           "  norm_num\n"
           "end PermanssonResearch.Composition.ApproxCompositionFixture.Negative\n")
    offset=len(positive.splitlines())
    lines=extra.splitlines()
    start=next(i for i,line in enumerate(lines) if line.startswith("theorem reject_"))
    stop=lines.index("  norm_num")
    return positive+extra,(offset+start+1,offset+stop+1)

def run_audit(root,output,timeout=600):
    root,out=Path(root).resolve(),Path(output).resolve()
    require(root!=out and root not in out.parents,"output inside source")
    out.mkdir(parents=True,exist_ok=False)
    report={"scope":"A01C2C_R4_APPROX_QUOTIENT_FOUR_ROLE_FIXED_REPLAY","status":"RUNNING",
            "independent_acceptance":False,"authenticated_ci_receipt":False,
            "sources":{},"executions":{},"negative_controls":{}}
    def git(*args):
        return subprocess.check_output(["git","--no-replace-objects","-C",str(root),*args],timeout=60)
    def save():
        (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    def recover(label,path):
        if path.is_file():
            for frame in failure_frames(label,path.read_bytes()):
                print("A01C2C_FAILURE_BYTES "+json.dumps(frame,sort_keys=True),flush=True)
    def execute(label,args,source=None):
        output_path=out/(label+".out")
        try:
            r=subprocess.run(args,cwd=root,capture_output=True,timeout=timeout)
            raw=r.stdout+b"\n"+r.stderr
        except (OSError,subprocess.TimeoutExpired) as exc:
            raw=(getattr(exc,"stdout",None) or b"")+b"\n"+(getattr(exc,"stderr",None) or b"")+b"\n"+str(exc).encode("utf-8")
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
        require(set(MODULES)<=set(manifest["source_blobs"]),"missing R4c modules")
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
            require(code==0 and not INVALID.search(log),"R4c module failed: "+compiler_summary(log))
        static=out/"ApproxQuotientStatic.lean"
        static.write_bytes(positive_probe().encode("utf-8"))
        positive("static",static,DECLS)
        raw=canonical_bytes(fixture())
        wire,checked=execute_approximate_quotient(raw)
        require(checked["status"]=="VERIFIED_EXACT_RATIONAL_CANDIDATE"
                and checked["checked_nodes"]==14 and checked["shared_work_units"]==720,
                "independent R4c graph/work check")
        _,upraw,_=parse_request(raw)
        source,meta=emit_approximate_quotient_source(raw,wire)
        require(meta["theorem_qualified_names"]==GEN_DECLS and meta["lean_status"]=="NOT_EXECUTED"
                and meta["scope"]=="FIXED_NEUTRAL_2x3_TO_1x3_FOUR_ROLE_SOURCE"
                and meta["origin_authenticated"] is False
                and meta["independent_acceptance"] is False
                and meta["empirical_identification"]=="NOT_IDENTIFIED"
                and meta["request_bytes_sha256"]==digest(raw) and meta["receipt_bytes_sha256"]==digest(wire)
                and meta["checked_receipt_sha256"]==checked["receipt_sha256"]
                and meta["upstream_request_bytes_sha256"]==digest(upraw)
                and meta["source_sha256"]==digest(source.encode("utf-8")),"generated source identity mismatch")
        generated=out/"ReifiedApproximateQuotient.lean"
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
            try:
                check_axioms(log,GEN_DECLS)
            except ValueError:
                ok=False
            report["negative_controls"][label]={"span":span,"probe_sha256":digest(neg.read_bytes()),
                "status":"EXPECTED_MATHEMATICAL_REJECTION" if ok else "INVALID_REJECTION","diagnostic":log[-1800:]}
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
        print("A01C2C_APPROX_QUOTIENT_CANDIDATE "+json.dumps(report,sort_keys=True),flush=True)

class ApproxQuotientLean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(GEN_DECLS),len(set(GEN_DECLS)))
        for label in NEGATIVES:
            pos="import PermanssonResearch.Composition.ApproxCompositionFixtures\n\n"
            neg,(lo,hi)=negative_probe(pos,label)
            self.assertTrue(neg.startswith(pos))
            ls=neg.splitlines()
            self.assertTrue(ls[lo-1].startswith("theorem reject_"+label))
            self.assertEqual(ls[hi-2:hi],["  clear hf","  norm_num"])

    def test_live_approx_quotient(self):
        parent=Path(tempfile.mkdtemp(prefix="permansson-a01c2c-",dir=os.environ.get("RUNNER_TEMP")))
        report=run_audit(ROOT,parent/"candidate",int(os.environ.get("PERMANSSON_A01C2C_CHECK_TIMEOUT","600")))
        self.assertEqual(report["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(report["static_axioms"]),set(DECLS))
        self.assertEqual(set(report["generated_axioms"]),set(GEN_DECLS))
        self.assertEqual(set(report["negative_controls"]),set(NEGATIVES))

if __name__=="__main__":
    unittest.main()
