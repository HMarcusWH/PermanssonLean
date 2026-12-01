"""M-04 source-bound compiler controls; no independent acceptance claim."""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
NS = "PermanssonResearch.Perturbation.FourProcessFactorization"
MODULES = ["PermanssonResearch/Perturbation/FourProcessFactorizationModel.lean","PermanssonResearch/Perturbation/FourProcessFactorizationCountermodel.lean","PermanssonResearch/Perturbation/FourProcessFactorizationPremises.lean"]
PROTECTED = {"PermanssonResearch/Perturbation/FiniteOccupationFactorization.lean":"c0aebf402915f1f0d7a96ca6987285fccd71cf49","PermanssonResearch/Perturbation/FiniteOccupationProperty.lean":"aab78720ded91f0cf9da46331302f809a7700742","PermanssonResearch/Perturbation/ContractiveOccupation.lean":"0f10a84626786b705ac9075e53c05b0ed889bf2d","PermanssonResearch/Perturbation/RegenerativeOccupationFactorization.lean":"89d20636156731ad37e629ea81a93c58e219e2c4","PermanssonResearch/Perturbation/RegenerativeFirstMomentFactorization.lean":"75cb9289d2c036c7016ea122bc3ea26c1453ea14","PermanssonResearch/Perturbation/RegenerativeData.lean":"f571e0441a63c06773a84d2aa733dee02a548485","PermanssonResearch/Perturbation/A04FourOutputNecessityCountermodel.lean":"540eac9a82eff6f5e7957c1588ae82b7909d00e9","PermanssonResearch/Perturbation/DirectDualContraction.lean":"f401fbd5c2f3cb3b4b475dba86856ed3ab1190ad","PermanssonResearch/StrategicWorld/DeterministicOrbit.lean":"40953692110d510dbca483321c67f8cf95004d24","PermanssonResearch/RegimeExit/OccupationPrefixDeletion.lean":"d5c5876ba1819045819a26983f4e4d97edf177c6","PermanssonLean/Regime/ConstitutiveMargin.lean":"05ca8cdea3d30e97fcdfe02466958ea8bfbde473","PermanssonLean/Regime/Constitution.lean":"8ceabd8d77483108bf55e094c30d8d4f08b52e07","verification/research/test_pr113_semantic_factorization_candidates.py":"46de566d426e3224a1881f6c9f2b85f1d805c1c9","verification/research/test_x1_normalized_literal_mutation.py":"0d441de6417c2f485f75f2cd0b105c02b1b0d717"}
DECLS = ["PermanssonResearch.Perturbation.FourProcessFactorization.phase_dist","PermanssonResearch.Perturbation.FourProcessFactorization.bit_dist","PermanssonResearch.Perturbation.FourProcessFactorization.intervention_applied","PermanssonResearch.Perturbation.FourProcessFactorization.matched_action_replacement","PermanssonResearch.Perturbation.FourProcessFactorization.update_held_fixed","PermanssonResearch.Perturbation.FourProcessFactorization.four_models_same_physical","PermanssonResearch.Perturbation.FourProcessFactorization.actual_four_process_rows","PermanssonResearch.Perturbation.FourProcessFactorization.baseline_kernel_eq","PermanssonResearch.Perturbation.FourProcessFactorization.step_twice","PermanssonResearch.Perturbation.FourProcessFactorization.terminal_fixed","PermanssonResearch.Perturbation.FourProcessFactorization.orbit_tail","PermanssonResearch.Perturbation.FourProcessFactorization.actual_pathLaw","PermanssonResearch.Perturbation.FourProcessFactorization.original_treatment_step_lipschitz","PermanssonResearch.Perturbation.FourProcessFactorization.treatment_step_defect","PermanssonResearch.Perturbation.FourProcessFactorization.comparison_pathLaw_nontrivial","PermanssonResearch.Perturbation.FourProcessFactorization.comparison_sets_eq","PermanssonResearch.Perturbation.FourProcessFactorization.descriptorEmpirical_eq_spec","PermanssonResearch.Perturbation.FourProcessFactorization.orbit_occupation","PermanssonResearch.Perturbation.FourProcessFactorization.actual_occupation_limits","PermanssonResearch.Perturbation.FourProcessFactorization.actual_property_value","PermanssonResearch.Perturbation.FourProcessFactorization.baseline_value","PermanssonResearch.Perturbation.FourProcessFactorization.original_treated_value","PermanssonResearch.Perturbation.FourProcessFactorization.perturbed_treated_value","PermanssonResearch.Perturbation.FourProcessFactorization.perturbed_treated_low","PermanssonResearch.Perturbation.FourProcessFactorization.perturbed_treated_high","PermanssonResearch.Perturbation.FourProcessFactorization.stationary_output","PermanssonResearch.Perturbation.FourProcessFactorization.three_actual_factorizations","PermanssonResearch.Perturbation.FourProcessFactorization.fourth_stationary_not_actual","PermanssonResearch.Perturbation.FourProcessFactorization.not_fourth_factorization","PermanssonResearch.Perturbation.FourProcessFactorization.no_common_fourth_factorization","PermanssonResearch.Perturbation.FourProcessFactorization.original_effect","PermanssonResearch.Perturbation.FourProcessFactorization.perturbed_effect_low","PermanssonResearch.Perturbation.FourProcessFactorization.original_margin_eq_one","PermanssonResearch.Perturbation.FourProcessFactorization.perturbed_margin_eq_zero","PermanssonResearch.Perturbation.FourProcessFactorization.fixed_stationary","PermanssonResearch.Perturbation.FourProcessFactorization.baseline_stationary","PermanssonResearch.Perturbation.FourProcessFactorization.treated_stationary","PermanssonResearch.Perturbation.FourProcessFactorization.fourth_low_stationary","PermanssonResearch.Perturbation.FourProcessFactorization.stationary_targets_distinct","PermanssonResearch.Perturbation.FourProcessFactorization.fourth_not_unique_stationary","PermanssonResearch.Perturbation.FourProcessFactorization.original_baseline_contraction","PermanssonResearch.Perturbation.FourProcessFactorization.original_treatment_contraction","PermanssonResearch.Perturbation.FourProcessFactorization.baseline_defect","PermanssonResearch.Perturbation.FourProcessFactorization.treatment_defect_bound","PermanssonResearch.Perturbation.FourProcessFactorization.descriptor_lipschitz","PermanssonResearch.Perturbation.FourProcessFactorization.score_kr","PermanssonResearch.Perturbation.FourProcessFactorization.functional_lipschitz","PermanssonResearch.Perturbation.FourProcessFactorization.DJ_targets","PermanssonResearch.Perturbation.FourProcessFactorization.no_fourth_strict_contraction","PermanssonResearch.Perturbation.FourProcessFactorization.no_fourth_regenerative_data","PermanssonResearch.Perturbation.FourProcessFactorization.weakened_premises_hold","PermanssonResearch.Perturbation.FourProcessFactorization.margin_difference_eq_one","PermanssonResearch.Perturbation.FourProcessFactorization.Φ_dirac","PermanssonResearch.Perturbation.FourProcessFactorization.phaseFintype","PermanssonResearch.Perturbation.FourProcessFactorization.bitFintype","PermanssonResearch.Perturbation.FourProcessFactorization.J_replacement_eq"]
NEGATIVES = {"false_fourth_low":["intervenedPropertyValue ψ (J true).intervention z0 = 1","perturbed_treated_low"],"false_margin":["constitutiveMargin (model true false) spec (family true) ψ (comparison true) (J true) = 1","perturbed_margin_eq_zero"],"false_surrogate":["intervenedPropertyValue ψ (J true).intervention z0 = Φ ((Measure.dirac z1).map descriptor)","perturbed_treated_low,stationary_output"],"false_unique":["(∃! ν : ProbabilityMeasure Y, Kernel.Invariant (model true true).inducedKernel ν.toMeasure)","eq_false fourth_not_unique_stationary"],"false_regeneration":["Nonempty (RegenerativeFactorization.Data (model true true).inducedKernel)","eq_false no_fourth_regenerative_data"],"false_strict":["(∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsW1Contraction (model true true).inducedKernel ρ)","eq_false no_fourth_strict_contraction"]}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def positive_probe():
    return ("import PermanssonResearch.Perturbation.FourProcessFactorizationPremises\n" +
            "".join(f"#check @{name}\n#print axioms {name}\n" for name in DECLS))

def negative_probe(positive, label):
    statement,rewrite = NEGATIVES[label]
    extra = ("\nopen MeasureTheory ProbabilityTheory Set\n"
             "open scoped ENNReal NNReal ProbabilityTheory\n"
             "open PermanssonLean PermanssonLean.RegimeSpecification PermanssonResearch.Perturbation\n"
             f"open {NS}\nnamespace {NS}.Negative\n"
             f"theorem reject_{label} : {statement} := by\n"
             f"  rw [{rewrite}]\n"
             + ("  norm_num [score,descriptor,z1]\n" if label == "false_surrogate" else "  norm_num\n")
             + f"end {NS}.Negative\n")
    lines=extra.splitlines()
    start=next(i for i,l in enumerate(lines) if l.startswith("theorem reject_"))
    end=next(i for i,l in enumerate(lines) if l.startswith("  norm_num"))
    return positive+extra,(len(positive.splitlines())+1+start,len(positive.splitlines())+1+end)

def run_audit(root, output_dir, timeout=600):
    from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection, INVALID
    root, out = Path(root).resolve(), Path(output_dir).resolve()
    require(out != root and root not in out.parents, "evidence output must be outside checkout")
    out.mkdir(parents=True, exist_ok=False)
    report = {"status": "RUNNING", "scope": "M04_ACTUAL_FOUR_PROCESS_CONDITIONAL_PREMISES",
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
            "lake-manifest.json", "verification/research/test_a04_actual_four_process.py",
            "verification/research/test_a04_actual_four_process_lean.py",
            "verification/research/a04_four_process_fixture.json"]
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
        pos = out / "FourProcessPositive.lean"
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
        print("A04_FOUR_PROCESS_CANDIDATE " + json.dumps(report, sort_keys=True), flush=True)



class A04Lean(unittest.TestCase):
    def test_negative_layout(self):
        self.assertEqual(len(DECLS),len(set(DECLS)))
        self.assertEqual(len(NEGATIVES),6)
        for label in NEGATIVES:
            pos=positive_probe()
            neg,(lo,hi)=negative_probe(pos,label)
            self.assertTrue(neg.startswith(pos))
            self.assertTrue(neg.splitlines()[lo-1].startswith("theorem reject_"))
            self.assertTrue(neg.splitlines()[hi-1].startswith("  norm_num"))

    def test_live_four_process(self):
        timeout=int(os.environ.get("PERMANSSON_A04_CHECK_TIMEOUT","600"))
        parent=Path(tempfile.mkdtemp(prefix="permansson-a04-",dir=os.environ.get("RUNNER_TEMP")))
        result=run_audit(ROOT,parent/"candidate",timeout)
        self.assertEqual(result["status"],"PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(result["negative_controls"]),set(NEGATIVES))
        self.assertEqual(set(result["axioms"]),set(DECLS))

if __name__ == "__main__":
    unittest.main()
