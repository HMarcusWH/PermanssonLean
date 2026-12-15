"""R4a source-bound compiler replay; static six-state source and literal four-state replay."""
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
from test_composition_quotient import make_request
from permansson_app.identity import canonical_bytes
from permansson_app.finite_world import exact_result
from permansson_app.proof.finite_emit import rational_expr
from permansson_app.proof.control_emit import _fin_case, _nat_case, _finset
from verification.research.composition.quotient_contracts import parse_request
from verification.research.composition.quotient_executor import execute_exact_quotient
from verification.research.composition.quotient_emit import emit_exact_quotient_source, MODULE

ROOT=Path(__file__).resolve().parents[2]
BASE="d184184cab2430083c014483c107b0d040afe4af"
BASE_TREE="c792e6fb79e79203a3e1d04533d854a9e6a1937d"
BASE_ROOT="3d703dc48288b853245177eb35a7a8021736c65a"
MANIFEST="research/post_v201/composition/a01c2_evidence_manifest.json"
DRIVER="verification/research/test_composition_quotient_lean.py"
MODULES=[
    "PermanssonResearch/Composition/ExactQuotientBinding.lean",
    "PermanssonResearch/Composition/QuotientPropertyTransport.lean",
    "PermanssonResearch/Composition/QuotientCompositionFixtures.lean",
]
DECLS=[
    "PermanssonResearch.Composition.checkExactQuotient_sound",
    "PermanssonResearch.Composition.checked_actual_lumpability",
    "PermanssonResearch.Composition.lumped_survival",
    "PermanssonResearch.Composition.lumped_prefix_value",
    "PermanssonResearch.Composition.checked_coarse_value",
    "PermanssonResearch.Composition.effect_image_eq",
    "PermanssonResearch.Composition.finite_margin_witness_transport",
    "PermanssonResearch.Composition.finite_margin_witness_unique",
    "PermanssonResearch.Composition.checked_role_transport",
    "PermanssonResearch.Composition.checked_coarse_tables",
    "PermanssonResearch.Composition.checked_pair_margin",
    "PermanssonResearch.Composition.checked_quotient_guarantee",
    "PermanssonResearch.Composition.quotient_after_pipeline",
    "PermanssonResearch.Composition.QuotientFixture.heldSix",
    "PermanssonResearch.Composition.QuotientFixture.six_original",
    "PermanssonResearch.Composition.QuotientFixture.six_approximate",
    "PermanssonResearch.Composition.QuotientFixture.six_matrix",
    "PermanssonResearch.Composition.QuotientFixture.six_survival",
    "PermanssonResearch.Composition.QuotientFixture.six_cq1",
    "PermanssonResearch.Composition.QuotientFixture.six_transport",
    "PermanssonResearch.Composition.QuotientFixture.six_external",
    "PermanssonResearch.Composition.QuotientFixture.six_receipts",
    "PermanssonResearch.Composition.QuotientFixture.six_property_checked",
    "PermanssonResearch.Composition.QuotientFixture.six_quotient_checked",
    "PermanssonResearch.Composition.QuotientFixture.six_composed",
    "PermanssonResearch.Composition.QuotientFixture.six_original_effects",
    "PermanssonResearch.Composition.QuotientFixture.six_approximate_effects",
    "PermanssonResearch.Composition.QuotientFixture.six_dropped_minimum_rejected",
    "PermanssonResearch.ApplicationBridge.QuotientReceipt.lumped_exit_value",
    "PermanssonResearch.ApplicationBridge.FiniteScoreReceipt.baseline_value",
    "PermanssonResearch.Composition.property_budget_after_pipeline"
]
GEN_DECLS=[
    "PermanssonResearch.Composition.ReifiedFiniteProvider.original_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.approximate_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.matrix_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.survival_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.cq1_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.transport_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.external_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.receipts_checked",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.composed",
    "PermanssonResearch.Composition.ReifiedFiniteProvider.literal_margin",
    "PermanssonResearch.Composition.ReifiedPropertyBudget.property_tables_checked",
    "PermanssonResearch.Composition.ReifiedPropertyBudget.property_values_checked",
    "PermanssonResearch.Composition.ReifiedPropertyBudget.property_budgets_checked",
    "PermanssonResearch.Composition.ReifiedPropertyBudget.composed_property_budget",
    "PermanssonResearch.Composition.ReifiedExactQuotient.quotient_checked",
    "PermanssonResearch.Composition.ReifiedExactQuotient.quotient_composed",
    "PermanssonResearch.Composition.ReifiedExactQuotient.coarse_comparison_count",
    "PermanssonResearch.Composition.ReifiedExactQuotient.literal_finite_margins"
]
SIX_DECLS=[
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_feasibility",
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_primitives",
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_matrices",
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_tables",
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_geometry",
    "PermanssonResearch.Composition.ReifiedSixQuotient.six_literal_margins"
]
NEGATIVES={
    "treatment_wrong_matrix": "checkExactQuotient payload { quotientData with K1 := coarse0 }",
    "wrong_property": "checkExactQuotient payload { quotientData with propertySet := quotientData.region }",
    "wrong_region": "checkExactQuotient payload { quotientData with region := quotientData.propertySet }",
    "dropped_comparison": "checkExactQuotient payload { quotientData with comparison := ∅ }",
    "false_margin": "checkExactQuotient payload { quotientData with originalMargin := 0 }",
    "wrong_time_table": "checkExactQuotient payload { quotientData with propertyTables := { quotientData.propertyTables with approximateBase := fun _ y => quotientData.propertyTables.approximateBase 0 y } }",
    "collapsed_cq1": "checkCQ1 quotientData.K0 quotientData.K1 quotientData.region quotientData.basin quotientData.comparison quotientData.propertySet subject.horizon subject.eta quotientData.originalMargin 0 0"
}
STATIC_NEGATIVE="six_dropped_minimum"
STATIC_EXPR="checkExactQuotient sixPayload { sixQuotient with comparison := {0} }"

def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def digest(raw):
    return sha256(raw).hexdigest()

def positive_probe():
    return ("import PermanssonResearch.Composition.QuotientCompositionFixtures\n"
            +"".join(f"#check @{n}\n#print axioms {n}\n" for n in DECLS))

def negative_probe(positive,label):
    require(positive.endswith("\n"),"positive source newline missing")
    static=label==STATIC_NEGATIVE
    expr=STATIC_EXPR if static else NEGATIVES[label]
    ns="PermanssonResearch.Composition.QuotientFixture" if static else MODULE
    extra=("\nnamespace "+ns+".Negative\n"
           "open PermanssonResearch.Composition\n"
           "open PermanssonResearch.ApplicationBridge.FiniteScoreReceipt\n"
           +(f"open {ns}\n" if static else
             "open PermanssonResearch.Composition.ReifiedFiniteProvider\nopen "+MODULE+"\n")
           +"set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n"
           +f"theorem reject_{label} : {expr} = true := by\n"
           f"  have hf : {expr} = false := by decide +kernel\n"
           "  rw [hf]\n"
           "  clear hf\n"
           "  norm_num\n"
           "end "+ns+".Negative\n")
    off=len(positive.splitlines())
    lines=extra.splitlines()
    start=off+1+next(i for i,l in enumerate(lines) if l.startswith("theorem reject_"))
    end=off+1+next(i for i,l in enumerate(lines) if l.startswith("  norm_num"))
    return positive+extra,(start,end)

def six_literal_probe(raw,wire):
    """Bind the static 2×3 source to the actual numeric request and receipt.
    No widening or reuse of the bounded generic reflection claim."""
    obj,_,q=parse_request(raw)
    got=json.loads(wire)
    s=q.upstream
    require((len(s.models[0].strategic),len(s.models[0].world),len(s.models[0].actions))==(2,3,2),
            "static fixture shape")
    rat=lambda v:rational_expr(exact_result(v,probability=True))
    def nest(values,dimensions,variables):
        if not dimensions:
            return rat(values)
        return _fin_case(variables[0],[nest(x,dimensions[1:],variables[1:]) for x in values],dimensions[0])
    def conjunction(name,clauses,proof="decide +kernel"):
        return ["theorem "+name+" :","  "+" ∧\n  ".join(clauses)+" := by","  "+proof,""]
    names=("source0","source1","sourceA0","sourceA1")
    fields=("K0","K1","A0","A1")
    tables=("originalBase","originalTreated","approximateBase","approximateTreated")
    roles=("k0","k1","a0","a1")
    lines=["import PermanssonResearch.Composition.QuotientCompositionFixtures","",
           "namespace PermanssonResearch.Composition.ReifiedSixQuotient",
           "open PermanssonResearch.Composition",
           "open PermanssonResearch.Composition.QuotientFixture",
           "set_option maxRecDepth 8192","set_option maxHeartbeats 0",""]
    clauses=[]
    # Static model has all actions feasible. This fixed receipt route checks
    # every alpha, P and U atom, not only the already induced matrix.
    for model,name in zip(s.models,names):
        S,X,A=model.strategic,model.world,model.actions
        require(all(model.feasible[u,x]==A for u in S for x in X),"static fixture feasible support")
        # Use model rationals directly with canonical textual encoding.
        from permansson_app.identity import rational_text
        vals=lambda seq:[rational_text(v) for v in seq]
        alpha=[[vals(model.alpha[u,x]) for x in X] for u in S]
        world=[[[vals(model.P[u,x,a]) for a in A] for x in X] for u in S]
        update=[[[[vals(model.U[u,x,a,xp]) for xp in X] for a in A] for x in X] for u in S]
        clauses.extend([
            f"(∀ (s : Fin 2) (x : Fin 3) (a : Fin 2), {name}.alpha s x a = "+nest(alpha,(2,3,2),("s","x","a"))+")",
            f"(∀ (s : Fin 2) (x : Fin 3) (a : Fin 2) (xp : Fin 3), {name}.world s x a xp = "+nest(world,(2,3,2,3),("s","x","a","xp"))+")",
            f"(∀ (s : Fin 2) (x : Fin 3) (a : Fin 2) (xp : Fin 3) (sp : Fin 2), {name}.update s x a xp sp = "+nest(update,(2,3,2,3,2),("s","x","a","xp","sp"))+")",
        ])
    # The static source's feasibility is independently reduced by triviality
    # on every input; no decidability premise for arbitrary Props is added.
    lines += ["theorem six_literal_feasibility (s : Fin 2) (x : Fin 3) (a : Fin 2) :",
              "  source0.feasible s x a ∧ source1.feasible s x a ∧ sourceA0.feasible s x a ∧ sourceA1.feasible s x a := by",
              "  exact ⟨trivial,trivial,trivial,trivial⟩",""]
    lines += conjunction("six_literal_primitives",clauses)
    upstream={n["id"]:n["provider_receipt"] for n in got["upstream_receipt"]["upstream_receipt"]["nodes"]}
    clauses=[]
    for field,role,node in zip(fields,roles,got["nodes"][:4]):
        K=upstream[role]["kernel"]
        C=node["result"]["coarse_kernel"]
        clauses.extend([
            f"(∀ (i j : Fin 6), sixPayload.receipt.{field}.entry i j = "+nest(K,(6,6),("i","j"))+")",
            f"(∀ (i j : Fin 3), sixQuotient.{field}.entry i j = "+nest(C,(3,3),("i","j"))+")",
        ])
    lines += conjunction("six_literal_matrices",clauses)
    clauses=[]
    for field,node in zip(tables,got["nodes"][:4]):
        for key,owner,n in (("fine_property_table","sixPropertyTables",6),
                            ("coarse_property_table","sixQuotient.propertyTables",3),
                            ("coarse_region_table","sixQuotient.regionTables",3)):
            values=node["result"][key]
            body=_nat_case("t.val",[nest(row,(n,),("y",)) for row in values],"(0 : ℚ)")
            clauses.append(f"(∀ (t : Fin 3) (y : Fin {n}), {owner}.{field} t.val y = "+body+")")
    lines += conjunction("six_literal_tables",clauses)
    geo=got["geometry"]
    indices=lambda seq:[s.states.index(y) for y in seq]
    clauses=[
        "sixSubject.region = "+_finset(indices(s.region),6),
        "sixSubject.basin = "+_finset(indices(s.basin),6),
        "sixSubject.comparison = "+_finset(indices(s.comparison),6),
        "sixSubject.propertySet = "+_finset(indices(s.property_set),6),
        "sixSubject.horizon = "+str(s.horizon),
        "sixSubject.target = .alpha",
        "sixSubject.firstStart = "+str(indices(s.comparison)[0]),
        "sixSubject.secondStart = "+str(indices(s.comparison)[1]),
        "sixQuotient.region = "+_finset(geo["region_image"],3),
        "sixQuotient.basin = "+_finset(geo["basin_image"],3),
        "sixQuotient.comparison = "+_finset(geo["comparison_image"],3),
        "sixQuotient.propertySet = "+_finset(geo["property_image"],3),
        "(∀ y : Fin 6, sixQuotient.projection y = "+_fin_case("y",list(map(str,q.projection)),6)+")",
    ]
    lines += conjunction("six_literal_geometry",clauses)
    v=got["nodes"][4]["result"]
    lines += conjunction("six_literal_margins",[
        "sixQuotient.originalMargin = "+rat(v["original"]["finite_margin"]),
        "sixQuotient.approximateMargin = "+rat(v["approximate"]["finite_margin"]),
        "sixPayload.receipt.delta0 = (1/10 : ℚ)",
        "sixPayload.receipt.deltaJ = 0",
        "sixSubject.eta = 0",
        "sixSubject.kappa = "+rat(v["original"]["finite_margin"]),
    ])
    lines += ["end PermanssonResearch.Composition.ReifiedSixQuotient",""]
    for name in SIX_DECLS:
        lines += ["#check @"+name,"#print axioms "+name]
    lines.append("")
    return "\n".join(lines)

def run_audit(root,output,timeout=600):
    root,out=Path(root).resolve(),Path(output).resolve()
    require(root!=out and root not in out.parents,"output inside source")
    out.mkdir(parents=True,exist_ok=False)
    report={"scope":"A01C2A_R4_EXACT_FINITE_QUOTIENT","status":"RUNNING",
            "independent_acceptance":False,"authenticated_ci_receipt":False,
            "sources":{},"executions":{},"negative_controls":{}}

    def git(*args):
        return subprocess.check_output(["git","--no-replace-objects","-C",str(root),*args],timeout=60)

    def save():
        (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")

    def recover(label,path):
        if path.is_file():
            for frame in failure_frames(label,path.read_bytes()):
                print("A01C2A_FAILURE_BYTES "+json.dumps(frame,sort_keys=True),flush=True)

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
                and manifest["six_literal_declarations"]==SIX_DECLS
                and manifest["negative_controls"]==[*NEGATIVES,STATIC_NEGATIVE],"manifest contract changed")
        require(git("rev-parse",BASE+"^{tree}").decode().strip()==BASE_TREE,"foreign baseline")
        git("merge-base","--is-ancestor",BASE,"HEAD")
        protected=manifest["protected_provider_blobs"]
        expected={**protected,**manifest["source_blobs"],DRIVER:manifest["compiler_driver_blob"]}
        expected = current_source_pins(git, MANIFEST, expected, report)
        require(len(expected)==manifest["expected_pinned_sources"],"duplicate/missing pin")
        require(set(MODULES)<=set(manifest["source_blobs"]),"missing R4 modules")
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
            require(code==0 and not INVALID.search(log),"R4 module failed: "+compiler_summary(log))
        static_source=positive_probe()
        static=out/"ExactQuotientStatic.lean"
        static.write_bytes(static_source.encode("utf-8"))
        positive("static",static,DECLS)
        raw=make_request()
        wire,checked=execute_exact_quotient(raw)
        source,meta=emit_exact_quotient_source(raw,wire)
        require(checked["status"]=="VERIFIED_EXACT_RATIONAL_CANDIDATE"
                and meta["lean_status"]=="NOT_EXECUTED" and meta["theorem_qualified_names"]==GEN_DECLS
                and meta["request_bytes_sha256"]==digest(raw) and meta["receipt_bytes_sha256"]==digest(wire)
                and meta["checked_receipt_sha256"]==checked["receipt_sha256"]
                and meta["source_sha256"]==digest(source.encode("utf-8")),"generated source identity mismatch")
        generated=out/"ReifiedExactQuotient.lean"
        generated.write_bytes(source.encode("utf-8"))
        (out/"generated_request.json").write_bytes(raw)
        (out/"generated_candidate_receipt.json").write_bytes(wire)
        report["generated_source_metadata"]=meta
        save()
        positive("generated",generated,GEN_DECLS)
        raw6=make_request("nontrivial")
        wire6,checked6=execute_exact_quotient(raw6)
        require(checked6["status"]=="VERIFIED_EXACT_RATIONAL_CANDIDATE","six-state independent check")
        six_source=six_literal_probe(raw6,wire6)
        six=out/"ReifiedSixQuotient.lean"
        six.write_bytes(six_source.encode("utf-8"))
        (out/"six_request.json").write_bytes(raw6)
        (out/"six_candidate_receipt.json").write_bytes(wire6)
        report["six_literal_source_metadata"]={"request_sha256":digest(raw6),
                "receipt_sha256":digest(wire6),"checked_receipt_sha256":checked6["receipt_sha256"],
                "source_sha256":digest(six.read_bytes()),"scope":"FIXED_STATIC_2x3_SOURCE_ONLY"}
        positive("six_literal",six,SIX_DECLS)
        for label in [*NEGATIVES,STATIC_NEGATIVE]:
            prefix=static_source if label==STATIC_NEGATIVE else source
            names=DECLS if label==STATIC_NEGATIVE else GEN_DECLS
            candidate,span=negative_probe(prefix,label)
            require(candidate.startswith(prefix),"positive generated source changed")
            neg=out/(label+".lean")
            neg.write_bytes(candidate.encode("utf-8"))
            code,log=execute(label,["lake","env","lean",str(neg)],neg)
            ok=semantic_rejection(code,log,span,neg)
            try:
                check_axioms(log,names)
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
        print("A01C2A_EXACT_QUOTIENT_CANDIDATE "+json.dumps(report,sort_keys=True),flush=True)

class ExactQuotientLean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(GEN_DECLS),18)
        self.assertEqual(len(GEN_DECLS),len(set(GEN_DECLS)))
        self.assertEqual(len(SIX_DECLS),6)
        for label in [*NEGATIVES,STATIC_NEGATIVE]:
            positive="import PermanssonResearch.Composition.QuotientCompositionFixtures\n\n"
            neg,(lo,hi)=negative_probe(positive,label)
            self.assertTrue(neg.startswith(positive))
            ls=neg.splitlines()
            self.assertTrue(ls[lo-1].startswith("theorem reject_"+label))
            self.assertEqual(ls[hi-2:hi],["  clear hf","  norm_num"])

    def test_live_exact_quotient(self):
        parent=Path(tempfile.mkdtemp(prefix="permansson-a01c2a-",dir=os.environ.get("RUNNER_TEMP")))
        report=run_audit(ROOT,parent/"candidate",int(os.environ.get("PERMANSSON_A01C2A_CHECK_TIMEOUT","600")))
        self.assertEqual(report["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(report["static_axioms"]),set(DECLS))
        self.assertEqual(set(report["generated_axioms"]),set(GEN_DECLS))
        self.assertEqual(set(report["six_literal_axioms"]),set(SIX_DECLS))
        self.assertEqual(set(report["negative_controls"]),set(NEGATIVES)|{STATIC_NEGATIVE})

if __name__=="__main__":
    unittest.main()
