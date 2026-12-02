"""M-06 actual canonical initial mismatch; source-bound fail-closed semantic controls."""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT=Path(__file__).resolve().parents[2]
NS="PermanssonResearch.Quotient.DiscountedInitialMismatchFixture"
MODULES=["PermanssonResearch/Quotient/DiscountedCanonicalInitialMismatch.lean","PermanssonResearch/Quotient/DiscountedLawFamilyMargin.lean","PermanssonResearch/Quotient/DiscountedInitialMarginTransport.lean","PermanssonResearch/Quotient/DiscountedInitialMismatchFixture.lean"]
PROTECTED={"PermanssonLean/StrategicWorld/Model.lean":"efb0ffdf87211e9b59d48a4fa54f6c0575ce1157","PermanssonLean/StrategicWorld/InducedKernel.lean":"9d8c1d37665e085c86e328477ba9b953d9b9fbba","PermanssonLean/StrategicWorld/PathLaw.lean":"90e5e9b55d9135d87a83eb9c975b283f0915fbdd","PermanssonLean/Quotient/PathLaw.lean":"eec7e0410475daa67b45fb5de1010c4e30c79c32","PermanssonLean/Quotient/KernelIntertwining.lean":"90ef59f2cc4d2c16d650eb2a635f78b024d1a3ec","PermanssonLean/Quotient/Compression.lean":"721931a95907e882f55ad214bfbd9b48c17b707c","PermanssonLean/Regime/ConstitutiveMargin.lean":"05ca8cdea3d30e97fcdfe02466958ea8bfbde473","PermanssonLean/Regime/Perturbation.lean":"60a469d5981be63eb15fd6f73567576c9ac97e9e","PermanssonLean/Regime/Property.lean":"2dea8b8aa233a7225f364e6a0fbc3d7adb82eebf","PermanssonLean/Probability/TotalVariation.lean":"7daf0f63f9398cc5e81785df1fdafbc525e7dd29","PermanssonLean/Probability/FinitePrefixTV.lean":"8a21a14a9ad19e4807aac97cc5fa0cf4c7dc8dd2","PermanssonLean/Intervention/Family.lean":"4212a459be07591d49d6bc8a5867d2b589c31f90","PermanssonLean/Intervention/Apply.lean":"fb110329ed713141c0fdc824ffcea7c0fb113d27","PermanssonResearch/Probability/EventTVCalculus.lean":"1bade8d87bd236859f36eadf7d8cb808ea890aa4","PermanssonResearch/Probability/DependentHistoryCommonMass.lean":"224dbb8f7871f2bf130c8e330f5d387b42e51374","PermanssonResearch/Probability/DiscountedInitialBudget.lean":"d6464ae2080ac8da79489bed694164a2b6a992a2","PermanssonResearch/Probability/SummablePathScores.lean":"beb02a19c49df743b4a306549e39f46c77111e61","PermanssonResearch/Probability/CompProdPushforward.lean":"f693058fd0ee8ea73eabaa9b7f3995f49e85b03b","PermanssonResearch/MultipleLimit/FiniteCanonicalPath.lean":"534bbb06b29bec1bbfe141e99c5ddb28c0cf5103","PermanssonResearch/MultipleLimit/StationaryCanonicalShift.lean":"178e6e4425e63c7ed111fe816e57b0e5dc42ebce","PermanssonResearch/Quotient/DiscountedCanonicalSourceWitness.lean":"5bc6096a983318a399d5fa5fd4196b1c55a73f50","PermanssonResearch/Quotient/DiscountedCanonicalBridge.lean":"cece7b58feeb717d696a28ec04795fb541993dc8","PermanssonResearch/Quotient/DiscountedProjectedOutputs.lean":"e62c870210b5a98b420715759fb8dc920f1d17ae","PermanssonResearch/Quotient/DiscountedCanonicalMarginClosure.lean":"96f86a243a3b88211de9b0fe6b8a80145eff8cd3","PermanssonResearch/Quotient/DiscountedOriginalMargin.lean":"aa572e5066e06efc987f28524b9273af84d27bb3","PermanssonResearch/Quotient/DiscountedCanonicalWitnessExamples.lean":"e79843e60a7c776d8352a91c0b2498260a8a6430","PermanssonResearch/Quotient/DiscountedOriginalMarginExamples.lean":"72d429f34b160dbeb54b7226900b01caf489f813","PermanssonResearch/Quotient/NonstationaryProjectedTransport.lean":"f050dc68b859285864d399737f15bf34514b6414","PermanssonResearch/Quotient/Q05ActualAtomClosure.lean":"e4ff8e00c18228776408ef58e86dfaf3ac27c8ed","PermanssonResearch/Quotient/Q05ActualOriginalMarginAdapter.lean":"35b21a1ede3e2d57b91804abba9a57b21925f98a","PermanssonResearch/Quotient/Q05ActualOriginalMarginWitnessFixture.lean":"e6d75b91a47f18f376f862b237988a7e524e86e5","PermanssonResearch/X1/TypedModels.lean":"2d57bc2e11f15f2862861aa8c63de9ce0712432a","PermanssonResearch/ConstitutiveQuasi/ComparisonTransport.lean":"947c9da36b3fa511045a9ec8cabacee7a096cdc9","verification/research/test_x1_normalized_literal_mutation.py":"0d441de6417c2f485f75f2cd0b105c02b1b0d717","verification/research/test_next04_discounted_outputs.py":"e4dec6449cf272cc51bdf5a1fa536053961828f2","verification/research/test_paper_discounted_initial_lean.py":"d0dbb2a573666eadd3727117643f8c1868453ff3","verification/research/test_q05_actual_atom_closure_lean.py":"cbeb8debda9f6932eb4675ec3411d68080e517a6","verification/research/test_q05_nonidentity_source_fixture.py":"9bdb55d21cf3071575099b491be9981634979b66","verification/research/test_m02_reactive_marked_path_lean.py":"95b7ad7c7d4da7b3528b2ad0a46afb24a46221fa","verification/research/test_m02_reactive_marked_path.py":"fc32e60e6bb71a7721ee19cfa17c236ba3e3f813","PermanssonResearch/MultiAgent/ReactiveMarkedHistoryRows.lean":"901ff4d820936d73be6d3413fc61259cc32208e8","PermanssonResearch/MultiAgent/ReactiveMarkedHistoryTransport.lean":"0ba4fb19c0eb7a6303d189755972e790daa4fd5a","PermanssonResearch/MultiAgent/ReactiveMarkedHistoryFixture.lean":"553089724b0158ebb1754a632118c1cded573c1c","verification/research/m02_reactive_marked_fixture.json":"d59f79a307c093e177a0ae35ff57df5b6060306f","research/paper_closures/post_v201/M02_RECONCILIATION.md":"35d9cd6e83eba7619fef564a93da3b5051477806","research/paper_closures/post_v201/m02_evidence_manifest.json":"6f8407d2a8d89bc86ee1aa70e142dc0b8baf239f"}
DECLS=["PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch.canonical_initial_mismatch_output_error","PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch.canonical_projected_marginal","PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch.canonical_initial_mismatch_marginal_tv","PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch.initialBudget_constant","PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch.initialBudget_zero_rows","PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch.initialBudget_zero_discount","PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch.initialBudget_full_initial","PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch.initialBudget_zero_common","PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch.initial_witness_output","PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch.initial_witness_constant_output","PermanssonResearch.Quotient.DiscountedLawFamilyMargin.law_effect_nonneg","PermanssonResearch.Quotient.DiscountedLawFamilyMargin.law_margin_le_member","PermanssonResearch.Quotient.DiscountedLawFamilyMargin.law_margin_abs_le_of_uniform","PermanssonResearch.Quotient.DiscountedLawFamilyMargin.actual_canonical_law_family_margin","PermanssonResearch.Quotient.DiscountedInitialMarginTransport.point_initial_budget_eq","PermanssonResearch.Quotient.DiscountedInitialMarginTransport.fine_dirac_margin_eq","PermanssonResearch.Quotient.DiscountedInitialMarginTransport.coarse_dirac_margin_eq","PermanssonResearch.Quotient.DiscountedInitialMarginTransport.actual_canonical_initial_margin_dirac_specialization","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_induced_row","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.baseline_identity_row","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_treatment_model","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_world_preserved","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.compression_state_id","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.compression_path_id","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_same_rows","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.twoMass_atom","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.twoMass_total","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.common_mass","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.common_fine","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.common_coarse","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.common_projected","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.fine_atom","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.coarse_atom","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.genuine_initial_mismatch","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.common_not_probability","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.witness_budget","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.zero_witness_budget","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_initial_marginals","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_time_zero_tv","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.scoreAt_measurable","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.scoreAt_bounds","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.single_score_value","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_time_zero_score","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_discounted_bound","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_zero_common_bound","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_zero_discount_bound","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.full_comparison_members","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_full_law_family_bound","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.reference_budget","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.variable_retained_two","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_variable_envelope","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.beta_zero_budget","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.no_zero_initial_budget","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.no_wrong_reference_budget","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.no_wrong_chronology_product","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.no_invalid_discount","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.mixed_not_original_dirac","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.malformed_fine_domination","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.malformed_projected_domination","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.lawMargin_bool","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.literal_full_fine_margin","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.literal_full_coarse_margin","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.literal_adverse_start_matters","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.literal_omitted_baseline_budget_fails","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_one_atom","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_fine_one_value","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_coarse_one_value","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_full_fine_margin","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_full_coarse_margin","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_separate_arm_errors","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_adverse_start_matters","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.actual_margin_requires_both_budgets","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.OriginalProjection.mixed_common_mass","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.OriginalProjection.mixed_fine_domination","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.OriginalProjection.mixed_coarse_domination","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.OriginalProjection.actual_nonidentity_mixed_bound","PermanssonResearch.Quotient.DiscountedInitialMismatchFixture.OriginalProjection.original_projection_dirac_margin"]
NEGATIVES={"false_fine_domination":["(Measure.dirac (keyState true) : Measure Y) ≤ (fineLaw false).toMeasure","eq_false malformed_fine_domination"],"false_projected_domination":["(Measure.dirac (keyState true) : Measure Y).map compression.stateMap ≤ (coarseLaw false).toMeasure","eq_false malformed_projected_domination"],"false_mass_one":["IsProbabilityMeasure (common false)","eq_false common_not_probability"],"false_erased_time_zero":["initialBudget 0 (1/10) varyingEta = 0","eq_false no_zero_initial_budget"],"false_erased_actual_score":["|fineValue compression (model false) (fineLaw false) 0 (scoreAt 0) - coarseValue (model false) (coarseLaw false) 0 (scoreAt 0)| = 0","actual_time_zero_score"],"false_wrong_budget":["initialBudget (9/10) (1/10) (fun _ => 1/50) = 13/59","eq_false no_wrong_reference_budget"],"false_unnormalized_discount":["initialBudget (9/10) (1/10) (fun _ => 1/50) = 140/59","reference_budget"],"false_chronology":["(1-(1/10:ℝ))*PermanssonResearch.Probability.DependentHistory.retained varyingEta 2 = (1-(1/10:ℝ))*(1-(1/5:ℝ))^2","eq_false no_wrong_chronology_product"],"false_discount_one":["(1:ℝ) < 1","eq_false no_invalid_discount"],"false_mixed_point":["(coarseLaw false).toMeasure = Measure.dirac (keyState false)","eq_false mixed_not_original_dirac"],"false_omitted_baseline":["|lawMargin comparison.members (fun i => fineValue compression (model false) (comparison.fine i) (1/2) (scoreAt 1)) (fun i => fineValue compression intervention.intervention.apply (comparison.fine i) (1/2) (scoreAt 1)) - lawMargin comparison.members (fun i => coarseValue (model false) (comparison.coarse i) (1/2) (scoreAt 1)) (fun i => coarseValue intervention.intervention.apply (comparison.coarse i) (1/2) (scoreAt 1))| ≤ (0:ℝ)+1/40","zero_add, eq_false actual_margin_requires_both_budgets"],"false_omitted_intervention":["|lawMargin comparison.members (fun i => fineValue compression (model false) (comparison.fine i) (1/2) (scoreAt 1)) (fun i => fineValue compression intervention.intervention.apply (comparison.fine i) (1/2) (scoreAt 1)) - lawMargin comparison.members (fun i => coarseValue (model false) (comparison.coarse i) (1/2) (scoreAt 1)) (fun i => coarseValue intervention.intervention.apply (comparison.coarse i) (1/2) (scoreAt 1))| ≤ (1/40:ℝ)+0","add_zero, eq_false actual_margin_requires_both_budgets"],"false_dropped_adverse":["lawMargin comparison.members (fun i => fineValue compression (model false) (comparison.fine i) (1/2) (scoreAt 1)) (fun i => fineValue compression intervention.intervention.apply (comparison.fine i) (1/2) (scoreAt 1)) = lawEffect (fun i => fineValue compression (model false) (comparison.fine i) (1/2) (scoreAt 1)) (fun i => fineValue compression intervention.intervention.apply (comparison.fine i) (1/2) (scoreAt 1)) false","eq_false actual_adverse_start_matters"]}

def require(ok,message):
    if not ok:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def positive_probe():
    return ("import PermanssonResearch.Quotient.DiscountedInitialMismatchFixture\n" +
            "".join(f"#check @{name}\n#print axioms {name}\n" for name in DECLS))

def negative_probe(positive,label):
    statement,rewrite=NEGATIVES[label]
    extra=("\nopen MeasureTheory ProbabilityTheory Set\n"
           "open scoped ENNReal ProbabilityTheory\n"
           "open PermanssonLean\n"
           f"open {NS}\nopen PermanssonResearch.Quotient.DiscountedCanonicalInitialMismatch\nopen PermanssonResearch.Quotient.DiscountedLawFamilyMargin\nnamespace {NS}.Negative\n"
           f"theorem reject_{label} : {statement} := by\n"
           f"  rw [{rewrite}]\n  norm_num\n"
           f"end {NS}.Negative\n")
    lines=extra.splitlines()
    start=next(i for i,l in enumerate(lines) if l.startswith("theorem reject_"))
    end=next(i for i,l in enumerate(lines) if l.startswith("  norm_num"))
    return positive+extra,(len(positive.splitlines())+1+start,len(positive.splitlines())+1+end)

def run_audit(root, output_dir, timeout=600):
    from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection, INVALID
    root, out = Path(root).resolve(), Path(output_dir).resolve()
    require(out != root and root not in out.parents, "evidence output must be outside checkout")
    out.mkdir(parents=True, exist_ok=False)
    report = {"status": "RUNNING", "scope": "M06_ACTUAL_CANONICAL_INITIAL_MISMATCH",
              "independent_acceptance": False, "authenticated_ci_receipt": False,
              "executions": {}, "negative_controls": {}}

    def save():
        (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", str(root), *args], timeout=30)

    def execute(label, args):
        try:
            run = subprocess.run(args, cwd=root, capture_output=True, timeout=timeout)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raw = str(exc).encode("utf-8")
            (out / (label + ".out")).write_bytes(raw)
            report["executions"][label] = {"command": args, "returncode": None,
                                            "log_sha256": digest(raw), "status": "INVALID_ENVIRONMENT"}
            save()
            raise
        raw = run.stdout + b"\n" + run.stderr
        (out / (label + ".out")).write_bytes(raw)
        report["executions"][label] = {"command": args, "returncode": run.returncode,
                                        "log_sha256": digest(raw)}
        save()
        return run.returncode, raw.decode("utf-8", errors="replace")

    try:
        require(not git("status", "--porcelain=v1", "--untracked-files=all").strip(), "dirty source checkout")
        report["head"] = git("rev-parse", "HEAD").decode().strip()
        report["tree"] = git("rev-parse", "HEAD^{tree}").decode().strip()
        report["ci_context_unverified"] = {k: os.environ.get(k) for k in
            ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}
        paths = list(PROTECTED) + list(MODULES) + ["PermanssonResearch.lean", "lean-toolchain",
            "lake-manifest.json", "verification/research/test_q1_initial_mismatch.py",
            "verification/research/test_q1_actual_initial_mismatch_lean.py",
            "verification/research/q1_initial_mismatch_fixture.json"]
        report["sources"] = {}
        for path in paths:
            raw = (root / path).read_bytes()
            require(raw == git("show", "HEAD:" + path), "non-Git source bytes: " + path)
            blob = git("rev-parse", "HEAD:" + path).decode().strip()
            if path in PROTECTED:
                require(blob == PROTECTED[path], "protected provider changed: " + path)
            report["sources"][path] = {"sha256": digest(raw), "git_blob": blob}
        require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.0", "wrong Lean pin")
        manifest = json.loads((root / "lake-manifest.json").read_bytes())
        require(any(p.get("name") == "mathlib" and p.get("rev") == "5ed2965256430c3649e86755f9576b54eca72435"
                    for p in manifest["packages"]), "wrong mathlib pin")
        cmd = ["lake", "env", "lean"]
        code, log = execute("compiler_version", cmd + ["--version"])
        require(code == 0 and "version 4.34.0," in log, "wrong measured compiler")
        for module in MODULES:
            code, log = execute(Path(module).stem, cmd + [str(root / module)])
            require(code == 0 and not INVALID.search(log), "module proof failed: " + module + "\n" + log[-3000:])
        positive = positive_probe()
        pos = out / "InitialMismatchPositive.lean"
        pos.write_bytes(positive.encode("utf-8"))
        report["positive_probe_sha256"] = digest(pos.read_bytes())
        code, log = execute("positive", cmd + [str(pos)])
        require(code == 0 and not INVALID.search(log), "positive audit failed: " + log[-3000:])
        report["axioms"] = check_axioms(log, DECLS)
        report["positive_type_and_axiom_output"] = log
        for label in NEGATIVES:
            candidate, span = negative_probe(positive, label)
            require(candidate.startswith(positive), "positive control changed")
            neg = out / (label + ".lean")
            neg.write_bytes(candidate.encode("utf-8"))
            code, log = execute(label, cmd + [str(neg)])
            accepted = semantic_rejection(code, log, span, neg)
            report["negative_controls"][label] = {"span": span, "probe_sha256": digest(neg.read_bytes()),
                "status": "EXPECTED_MATHEMATICAL_REJECTION" if accepted else "INVALID_REJECTION",
                "diagnostic": log[-1800:]}
            require(accepted, "not the intended negative " + label + ": " + log[-1800:])
        require(git("rev-parse", "HEAD").decode().strip() == report["head"], "source head changed")
        require(all(digest((root / p).read_bytes()) == v["sha256"] for p, v in report["sources"].items()),
                "source bytes changed")
        require(not git("status", "--porcelain=v1", "--untracked-files=all").strip(), "source checkout changed")
        report["status"] = "PASS_CANDIDATE_EXECUTION"
        return report
    except Exception as exc:
        report.update(status="FAIL", error=str(exc))
        raise
    finally:
        save()
        print("M06_INITIAL_MISMATCH_CANDIDATE " + json.dumps(report, sort_keys=True), flush=True)




class InitialMismatchLean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(NEGATIVES),13)
        for label in NEGATIVES:
            pos=positive_probe()
            neg,(lo,hi)=negative_probe(pos,label)
            self.assertTrue(neg.startswith(pos))
            self.assertTrue(neg.splitlines()[lo-1].startswith("theorem reject_"))
            self.assertEqual(neg.splitlines()[hi-1],"  norm_num")

    def test_live_initial_mismatch(self):
        timeout=int(os.environ.get("PERMANSSON_M06_CHECK_TIMEOUT","600"))
        parent=Path(tempfile.mkdtemp(prefix="permansson-m06-",dir=os.environ.get("RUNNER_TEMP")))
        result=run_audit(ROOT,parent/"candidate",timeout)
        self.assertEqual(result["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(result["negative_controls"]),set(NEGATIVES))
        self.assertEqual(set(result["axioms"]),set(DECLS))

if __name__ == "__main__":
    unittest.main()
