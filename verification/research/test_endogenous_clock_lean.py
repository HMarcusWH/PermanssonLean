"""M-03 actual source-bound clock proofs and isolated false controls."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
NS = "PermanssonResearch.MultiAgent.EndogenousClock"
FS = NS + ".Fixture"
DS = NS + ".DeterministicReconciliation"
MS = "PermanssonResearch.MultiAgent.MeasurableNatPrivateClock"
RS = MS + ".RealFixture"
MODULES = tuple("PermanssonResearch/MultiAgent/" + name + ".lean" for name in (
    "EndogenousClock", "EndogenousClockTransport", "ClockAutonomy", "EndogenousClockFixture"))
PROTECTED = {
    "PermanssonResearch/MultiAgent/PrivateClock.lean": "a4972707d735a5c2ed32da521d7f33cd5dba8ea2",
    "PermanssonResearch/MultiAgent/PrivateClockTransport.lean": "58a0fd62e184642b010d03e0c0b0534c286a81db",
    "PermanssonResearch/MultiAgent/MeasurableNatPrivateClock.lean": "709e8c490ae50f4075ee30f881bc61a135c39a53",
    "PermanssonResearch/MultiAgent/MeasurableNatClockTransport.lean": "3e92196a9db3ba2ca0e6908ea84f6e0cedf6bdd8",
    "PermanssonResearch/MultiAgent/MeasurableNatClockFixture.lean": "d9f5012a3bd81e44fdd6a7d2abadd70c0120ea65",
    "PermanssonResearch/MultiAgent/Protocols.lean": "ea38c5498e85c03d24c6cc6a553a5f33cde406f2",
    "PermanssonResearch/MultiAgent/ChronologicalPathLaw.lean": "f8cc631874da0a04efb96d1709c11f7dcb61fc46",
    "PermanssonResearch/MultiAgent/AutonomousKey.lean": "0a60e1f9c3a2c0bd0b4d09a14a0b484739b4d0da",
    "PermanssonLean/StrategicWorld/InducedKernel.lean": "9d8c1d37665e085c86e328477ba9b953d9b9fbba",
    "verification/research/test_paper_measurable_clock_lean.py": "650d81d79ae79904839e88cf5122537fcdbda1c3",
    "verification/research/test_final_closure_more_false_semantics_lean.py": "280bdc30032539b023753b75738f578d9960f5b5",
    "verification/research/test_f1_multiagent_protocols.py": "a3fed94b4ac4da7d65c609eaf815814f8cbb1676",
    "verification/research/test_x1_normalized_literal_mutation.py": "0d441de6417c2f485f75f2cd0b105c02b1b0d717",
}
DECLS = tuple(NS + "." + n for n in (
    "anchor_action", "anchor_update", "generator_deterministic", "inherited_feasibility",
    "inherited_exogeneity", "update_clock_mass", "closedLoop_retained_clock", "protocol_world_eq",
    "history_atom", "strip_attach", "actual_history_atom", "actual_endogenous_clock_row",
    "chronologicalKernel_eq_actual", "endogenous_clock_full_path", "deterministic_projection",
    "clock_autonomy_of_key_factor", "not_strict_of_same_key_clock_ne",
)) + tuple(FS + "." + n for n in (
    "strict_schedule", "game_exogenous", "own_clock_strict", "own_clock_exogenous",
    "treated_clock_not_strict", "outcome_clock_not_strict", "treated_key_equal",
    "treated_zero_mass", "treated_one_mass", "treatment_is_closedLoop", "treatment_same_world",
    "actual_mark_mass", "baseline_mark_stalls", "treatment_mark_advances", "treatment_wrong_clock_zero",
    "sampled_outcome_stalls", "wrong_old_world_clock_zero", "old_world_mutant_advances",
    "advancing_first_mark", "stalled_first_mark", "finite_stalled_not_advancing",
)) + tuple(DS + "." + n for n in (
    "stalled_real_projection", "stalled_real_update", "stalled_not_advancing", "constant_schedule_projection_equal",
)) + tuple(MS + "." + n for n in (
    "advancing_update", "inherited_strictness", "actual_row", "actual_projection", "natural_projection",
)) + tuple(RS + "." + n for n in (
    "stalled_clock_rejected", "full_actual_real_projection", "scheduled_actions_differ", "clocked_strict",
))
NEGATIVES = {
    "treated_clock_stall": ("markMass true treatedNext false false false = 1", "treatment_wrong_clock_zero"),
    "wrong_world_chronology": ("markMass true outcomeNext false true true = 1", "wrong_old_world_clock_zero"),
    "equal_key_equal_clock_mass": (
        "(anchor schedule treatedNext).update (input false false false false false) (Set.univ ×ˢ {true}) = "
        "(anchor schedule treatedNext).update (input false false true false false) (Set.univ ×ˢ {true})",
        "treated_zero_mass,treated_one_mass"),
    "advancing_clock_erased": ("markMass false advancing false false true = 0", "advancing_first_mark"),
    "stalled_clock_erased": ("markMass false stalled false false false = 0", "stalled_first_mark"),
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def positive_probe():
    return ("import PermanssonResearch.MultiAgent.EndogenousClockFixture\n" +
            "".join(f"#check @{name}\n#print axioms {name}\n" for name in DECLS))


def negative_probe(positive, label):
    statement, rewrite = NEGATIVES[label]
    extra = ("\nopen MeasureTheory ProbabilityTheory Set\nopen scoped ENNReal ProbabilityTheory\n"
             "open PermanssonLean PermanssonResearch.MultiAgent\n"
             f"open {NS} {FS}\nnamespace {FS}.Negative\n"
             f"theorem reject_{label} : {statement} := by\n"
             f"  rw [{rewrite}]\n  norm_num\nend {FS}.Negative\n")
    first = len(positive.splitlines()) + 1
    lines = extra.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("theorem reject_"))
    return positive + extra, (first + start, first + lines.index("  norm_num"))


def run_audit(root, output_dir, timeout=600):
    from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection, INVALID
    root, out = Path(root).resolve(), Path(output_dir).resolve()
    require(out != root and root not in out.parents, "evidence output must be outside checkout")
    out.mkdir(parents=True, exist_ok=False)
    report = {"status": "RUNNING", "scope": "FINITE_INPUT_DEPENDENT_CLOCK_AND_ORIGINAL_F02",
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
            "lake-manifest.json", "verification/research/test_endogenous_clock.py",
            "verification/research/test_endogenous_clock_lean.py"]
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
        pos = out / "ClockPositive.lean"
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
        print("F02_ENDOGENOUS_CLOCK_CANDIDATE " + json.dumps(report, sort_keys=True), flush=True)


class EndogenousClockLean(unittest.TestCase):
    def test_isolated_negative_probes(self):
        positive = positive_probe()
        self.assertEqual(len(DECLS), 51)
        self.assertEqual(len(DECLS), len(set(DECLS)))
        self.assertEqual(len(NEGATIVES), 5)
        for name, (statement, rewrite) in NEGATIVES.items():
            negative, (first, last) = negative_probe(positive, name)
            self.assertTrue(negative.startswith(positive))
            self.assertGreater(first, len(positive.splitlines()))
            self.assertEqual(negative.splitlines()[first - 1:last],
                             [f"theorem reject_{name} : {statement} := by", f"  rw [{rewrite}]", "  norm_num"])

    def test_live_clock_correspondence(self):
        timeout = int(os.environ.get("PERMANSSON_F02_CHECK_TIMEOUT", "600"))
        parent = Path(tempfile.mkdtemp(prefix="permansson-f02-", dir=os.environ.get("RUNNER_TEMP")))
        result = run_audit(ROOT, parent / "candidate", timeout)
        self.assertEqual(result["status"], "PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(result["negative_controls"]), set(NEGATIVES))
        self.assertEqual(set(result["axioms"]), set(DECLS))


if __name__ == "__main__":
    unittest.main()
