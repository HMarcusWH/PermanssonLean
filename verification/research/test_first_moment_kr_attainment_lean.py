"""M-08a/c actual first-moment KR proofs, strict semantic negatives, and source binding."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection, INVALID
from test_a04_actual_four_process import check_exact_additive_root, check_research_root

ROOT = Path(__file__).resolve().parents[2]
BASE = "b21022251ec981267ad7f36dfcf19f2296633b30"
BASE_ROOT = "10940db51827dc603e30d924c4b116ba07529a88"
NS = "PermanssonResearch.Probability.FirstMomentAttainment"
FIX = NS + ".Fixture"
MANIFEST = "research/paper_closures/post_v201/a01_abstract_kr_evidence_manifest.json"
MODULES = (
    "PermanssonResearch/Probability/FirstMomentDualAttainment.lean",
    "PermanssonResearch/Probability/KRComplementaryEquality.lean",
    "PermanssonResearch/Probability/FirstMomentKRAttainmentFixture.lean",
)
DECLS = tuple(NS+"."+name for name in (
    "normalized_closed",
    "normalized_abs_le",
    "normalized_compact",
    "normalized_nonempty",
    "normalized_lipschitz",
    "normalize_mem",
    "normalized_neg",
    "normalized_integrable",
    "signed_normalize",
    "signed_neg",
    "clip_abs_le",
    "clip_isKRTest",
    "clip_tendsto",
    "integral_clip_tendsto",
    "firstMoment_signed_le",
    "quantizedIntegral_continuous",
    "quantizedIntegral_eq",
    "quantized_integrable",
    "integral_quantized_error",
    "integral_continuousOn",
    "signed_continuousOn",
    "firstMoment_exists_optimal_potential",
    "finite_normalized_compatibility",
    "finite_signed_compatibility",
    "slack_nonneg",
    "first_pullback_integrable",
    "second_pullback_integrable",
    "slack_integrable",
    "actual_coupling_gap",
    "optimal_ae_complementary",
    "ae_complementary_certifies",
    "exists_potential_for_optimal_coupling",
)) + tuple(FIX+"."+name for name in (
    "half_ne_zero",
    "half_ne_one",
    "target_atom_real",
    "target_atom_positive",
    "nat_dist_zero",
    "mean_series",
    "source_moment",
    "target_moment",
    "target_mean",
    "potential_normalized",
    "graph_measurable",
    "actual_cost",
    "graph_atom",
    "graph_atom_ne_zero",
    "actual_complementary",
    "actual_optimal",
    "actual_dual_attains",
    "actual_W1",
    "signed_value",
    "reverse_value",
    "all_graph_atoms_saturate",
    "no_bounded_signed_attainer",
    "no_bounded_absolute_attainer",
    "clipped_strict",
    "clipped_converges",
    "equal_law_zero",
    "equal_law_distinct_potentials",
    "heavyTarget_probability",
    "heavyTarget_no_first_moment",
    "reverse_not_complementary",
    "excessive_slope_rejected",
    "general_attainment_on_fixture",
    "conditional_pair_on_fixture",
)) + (
    "PermanssonResearch.Probability.firstMoment_couplingW1_eq_dual_supremum",
    "PermanssonResearch.Probability.firstMoment_couplingW1_le_of_w1DualLE",
    "PermanssonResearch.Probability.FiniteKR.finite_exists_optimal_kr_potential",
    "PermanssonResearch.Probability.FiniteKR.finite_exists_complementary_pair",
    "PermanssonResearch.Probability.FiniteKR.Fixture.actual_W1",
)
NEGATIVES = {
    "wrong_orientation": (
        "signedDual source target (fun n => -potential n) = couplingW1 source target",
        "rw [reverse_value, actual_W1]"),
    "false_zero_distance": (
        "couplingW1 source target = 0",
        "rw [actual_W1]"),
    "bounded_signed_attainer": (
        "∃ f : ℕ → ℝ, IsKRTest f ∧ signedDual source target f = couplingW1 source target",
        "rw [eq_false no_bounded_signed_attainer]"),
    "bounded_absolute_attainer": (
        "∃ f : ℕ → ℝ, IsKRTest f ∧ |signedDual source target f| = couplingW1 source target",
        "rw [eq_false no_bounded_absolute_attainer]"),
    "clipped_attains": (
        "signedDual source target (clip 4 potential) = 1",
        "rw [eq_false (ne_of_lt (clipped_strict 4))]"),
    "false_unique_normalized_potential": (
        "potential 1 = (fun n => -potential n) 1",
        ""),
    "false_nonzero_equal_law": (
        "couplingW1 target target = 1",
        "rw [equal_law_zero]"),
    "false_heavy_first_moment": (
        "Integrable (fun n : ℕ => dist n 0) heavyTarget",
        "rw [eq_false heavyTarget_no_first_moment]"),
    "reversed_complementarity": (
        "∀ᵐ z ∂actualCoupling.law, (-potential z.1) - (-potential z.2) = dist z.1 z.2",
        "rw [eq_false reverse_not_complementary]"),
    "excessive_slope": (
        "(fun n : ℕ => -(2 : ℝ) * (n : ℝ)) ∈ normalizedPotentials (0 : ℕ)",
        "rw [eq_false excessive_slope_rejected]"),
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def positive_probe():
    return ("import PermanssonResearch.Probability.FirstMomentKRAttainmentFixture\n"
            "import PermanssonResearch.Probability.FiniteKRComplementarityFixture\n"
            + "".join(f"#check @{name}\n#print axioms {name}\n" for name in DECLS))


def negative_probe(positive, label):
    statement, rewrite = NEGATIVES[label]
    extra = ("\nopen MeasureTheory ProbabilityTheory Filter Set\n"
             "open scoped BigOperators ENNReal NNReal Topology\n"
             "open PermanssonResearch.Probability\n"
             f"open {NS} {FIX}\n"
             f"namespace {FIX}.Negative\n"
             f"theorem reject_{label} : {statement} := by\n"
             + (f"  {rewrite}\n" if rewrite else "")
             + "  norm_num [potential]\n"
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
    report = {"scope": "M08_FIRST_MOMENT_KR_DUAL_AND_CONDITIONAL_AE", "status": "RUNNING",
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
        expected["verification/research/test_first_moment_kr_attainment_lean.py"]=manifest["compiler_driver_blob"]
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
        pos=out/"FirstMomentKRPositive.lean"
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
        print("M08_FIRST_MOMENT_KR_CANDIDATE "+json.dumps(report,sort_keys=True),flush=True)


class FirstMomentKRLean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(DECLS),70)
        self.assertEqual(len(NEGATIVES),10)
        for label in NEGATIVES:
            positive=positive_probe()
            neg,(lo,hi)=negative_probe(positive,label)
            self.assertTrue(neg.startswith(positive))
            self.assertTrue(neg.splitlines()[lo-1].startswith("theorem reject_"))
            self.assertEqual(neg.splitlines()[hi-1],"  norm_num [potential]")

    def test_live_first_moment_kr(self):
        timeout=int(os.environ.get("PERMANSSON_M08_CHECK_TIMEOUT","600"))
        parent=Path(tempfile.mkdtemp(prefix="permansson-m08-",dir=os.environ.get("RUNNER_TEMP")))
        report=run_audit(ROOT,parent/"candidate",timeout)
        self.assertEqual(report["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(report["axioms"]),set(DECLS))
        self.assertEqual(set(report["negative_controls"]),set(NEGATIVES))


if __name__=="__main__":
    unittest.main()
