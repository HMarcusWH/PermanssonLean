"""M-08b actual optimal coupling and joint KR proofs, strict negatives and source binding."""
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
BASE = "f02681cccd5ba4431fb9c5cfc5bef112c3c903e0"
BASE_ROOT = "80aa41e8548a2a0f6739951d532a0b40164819b5"
NS = "PermanssonResearch.Probability.FirstMomentAttainment"
FIX = "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture"
MANIFEST = "research/paper_closures/post_v201/a01_primal_attainment_evidence_manifest.json"
MODULES = [
    "PermanssonResearch/Probability/FixedMarginalCompactness.lean",
    "PermanssonResearch/Probability/OptimalCouplingAttainment.lean",
    "PermanssonResearch/Probability/JointKRAttainment.lean",
    "PermanssonResearch/Probability/OptimalCouplingAttainmentFixture.lean"
]
DECLS = [
    "PermanssonResearch.Probability.FirstMomentAttainment.integrableCoupling_mem_fixedMarginalCouplings",
    "PermanssonResearch.Probability.FirstMomentAttainment.fixedMarginalCouplings_first",
    "PermanssonResearch.Probability.FirstMomentAttainment.fixedMarginalCouplings_second",
    "PermanssonResearch.Probability.FirstMomentAttainment.fixedMarginalCouplings_nonempty",
    "PermanssonResearch.Probability.FirstMomentAttainment.fixedMarginalCouplings_closed",
    "PermanssonResearch.Probability.FirstMomentAttainment.coupling_compl_prod_le",
    "PermanssonResearch.Probability.FirstMomentAttainment.fixedMarginalCouplings_tight",
    "PermanssonResearch.Probability.FirstMomentAttainment.fixedMarginalCouplings_compact",
    "PermanssonResearch.Probability.FirstMomentAttainment.truncatedTransportCost_apply",
    "PermanssonResearch.Probability.FirstMomentAttainment.truncatedCost_continuous",
    "PermanssonResearch.Probability.FirstMomentAttainment.truncatedTransportCost_integrable",
    "PermanssonResearch.Probability.FirstMomentAttainment.truncatedCost_le_cost",
    "PermanssonResearch.Probability.FirstMomentAttainment.truncatedTransportCost_tendsto",
    "PermanssonResearch.Probability.FirstMomentAttainment.truncatedCost_tendsto",
    "PermanssonResearch.Probability.FirstMomentAttainment.cost_eq_iSup_truncatedCost",
    "PermanssonResearch.Probability.FirstMomentAttainment.cost_lowerSemicontinuousOn",
    "PermanssonResearch.Probability.FirstMomentAttainment.firstMoment_exists_optimal_coupling",
    "PermanssonResearch.Probability.FirstMomentAttainment.firstMoment_exists_optimal_kr_pair",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.succ_measurable",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.shifted_moment",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.shifted_atom",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.target_atom_ne_zero",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.shifted_atom_ne_zero",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.successorGraph_measurable",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.successor_distance",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.successor_cost",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.successor_complementary",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.successor_optimal",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.shifted_dual_attains",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.shifted_W1",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.independent_bad_atom",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.independent_not_complementary",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.independent_not_optimal",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.independent_cost_strict",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.shifted_joint_pair",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.wrong_first_marginal",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.wrong_second_marginal",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.zero_truncation_not_full",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.diagonal_cost_zero",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.diagonal_optimal",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.twoAtoms_probability",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.twoAtoms_map",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.twoAtoms_integrable",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.twoAtoms_integral",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.tied_cost",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.tied_W1",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.tied_optimal",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.tied_plans_distinct",
    "PermanssonResearch.Probability.FirstMomentAttainment.PrimalFixture.allProbabilities_not_compact",
    "PermanssonResearch.Probability.FirstMomentAttainment.firstMoment_exists_optimal_potential",
    "PermanssonResearch.Probability.FirstMomentAttainment.exists_potential_for_optimal_coupling",
    "PermanssonResearch.Probability.FirstMomentAttainment.ae_complementary_certifies",
    "PermanssonResearch.Probability.FirstMomentAttainment.Fixture.heavyTarget_no_first_moment",
    "PermanssonResearch.Probability.FirstMomentAttainment.Fixture.reverse_not_complementary",
    "PermanssonResearch.Probability.FiniteKR.Fixture.actual_W1"
]
NEGATIVES = {
    "wrong_first_marginal": [
        "successorCoupling.law.map Prod.fst = source",
        "rw [eq_false wrong_first_marginal]"
    ],
    "wrong_second_marginal": [
        "successorCoupling.law.map Prod.snd = target",
        "rw [eq_false wrong_second_marginal]"
    ],
    "false_product_optimal": [
        "independentCoupling.cost = couplingW1 target shifted",
        "rw [eq_false independent_not_optimal]"
    ],
    "false_product_complementarity": [
        "∀ᵐ z ∂independentCoupling.law, potential z.1 - potential z.2 = dist z.1 z.2",
        "rw [eq_false independent_not_complementary]"
    ],
    "false_shifted_zero": [
        "couplingW1 target shifted = 0",
        "rw [shifted_W1]"
    ],
    "fixed_truncation": [
        "truncatedCost 0 (asProbabilityCoupling successorCoupling) = successorCoupling.cost",
        "rw [eq_false zero_truncation_not_full]"
    ],
    "false_heavy_moment": [
        "Integrable (fun n : ℕ => dist n 0) heavyTarget",
        "rw [eq_false heavyTarget_no_first_moment]"
    ],
    "reversed_old_orientation": [
        "∀ᵐ z ∂actualCoupling.law, (-potential z.1) - (-potential z.2) = dist z.1 z.2",
        "rw [eq_false reverse_not_complementary]"
    ],
    "false_unique_plan": [
        "(tiedCoupling false).law = (tiedCoupling true).law",
        "rw [eq_false tied_plans_distinct]"
    ],
    "false_diagonal_cost": [
        "diagonalCoupling.cost = 1",
        "rw [diagonal_cost_zero]"
    ],
    "false_compact_all_probabilities": [
        "IsCompact (Set.univ : Set (ProbabilityMeasure ℕ))",
        "rw [eq_false allProbabilities_not_compact]"
    ]
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def positive_probe():
    return ("import PermanssonResearch.Probability.OptimalCouplingAttainmentFixture\n"
            "import PermanssonResearch.Probability.FiniteKRComplementarityFixture\n"
            + "".join(f"#check @{name}\n#print axioms {name}\n" for name in DECLS))


def negative_probe(positive, label):
    statement, rewrite = NEGATIVES[label]
    extra = ("\nopen MeasureTheory ProbabilityTheory Filter Set\n"
             "open scoped BigOperators ENNReal NNReal Topology\n"
             "open PermanssonResearch.Probability\n"
             f"open {NS} {NS}.Fixture {FIX}\n"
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
    report = {"scope": "M08B_POLISH_PRIMAL_AND_JOINT_KR", "status": "RUNNING",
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
        expected["verification/research/test_optimal_coupling_attainment_lean.py"]=manifest["compiler_driver_blob"]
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
        pos=out/"OptimalCouplingPositive.lean"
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
        print("M08B_POLISH_PRIMAL_CANDIDATE "+json.dumps(report,sort_keys=True),flush=True)


class OptimalCouplingLean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(DECLS),55)
        self.assertEqual(len(NEGATIVES),11)
        for label in NEGATIVES:
            positive=positive_probe()
            neg,(lo,hi)=negative_probe(positive,label)
            self.assertTrue(neg.startswith(positive))
            self.assertTrue(neg.splitlines()[lo-1].startswith("theorem reject_"))
            self.assertEqual(neg.splitlines()[hi-1],"  norm_num [potential]")

    def test_live_optimal_coupling(self):
        timeout=int(os.environ.get("PERMANSSON_M08B_CHECK_TIMEOUT","600"))
        parent=Path(tempfile.mkdtemp(prefix="permansson-m08b-",dir=os.environ.get("RUNNER_TEMP")))
        report=run_audit(ROOT,parent/"candidate",timeout)
        self.assertEqual(report["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(report["axioms"]),set(DECLS))
        self.assertEqual(set(report["negative_controls"]),set(NEGATIVES))


if __name__=="__main__":
    unittest.main()
