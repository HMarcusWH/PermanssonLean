"""E-05 actual Euclidean proof, exact source binding and semantic rejections.

The Research workflow discovers this test without policy changes. Observations
are technical evidence only, not a detached independent acceptance decision.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = "verification/research/e05_zero_gap_fixture.lean"
MODULE = "PermanssonResearch/Specialized/GramDegeneracy.lean"
NS = "PermanssonResearch.Specialized"
FS = NS + ".E05ZeroGapFixture"
MASK = NS + ".E05FullGramMaskingCountermodel"
BRIDGE = "PermanssonResearch.ApplicationBridge.RationalAlgebraReceipt"
PROTECTED = {
    "PermanssonResearch/Specialized/GramSeparation.lean": "996c2fe096da5ef496b2972ed03e5495a2747ff7",
    "PermanssonResearch/Specialized/E05FullGramMaskingCountermodel.lean": "36dbaa0b08d79f5beaa4996df838182861859163",
    "PermanssonResearch/ApplicationBridge/RationalAlgebraReceipt.lean": "e29d683e0072463e4fbc02ce034f090cb3343f58",
    "verification/research/test_e05_full_gram_masking_lean.py": "0b29c6fe6c06d5969b95f32436a6dfed099746d5",
    "verification/research/test_x1_normalized_literal_mutation.py": "0d441de6417c2f485f75f2cd0b105c02b1b0d717",
}
DECLS = tuple(NS + "." + name for name in (
    "gramWitness_eq_zero_of_gap_zero", "signedGram_zero_of_gap_zero",
    "unitGramWitness_eq_zero_of_gap_zero", "unitWitness_not_unit_of_gap_zero",
    "strict_negative_requires_gap", "signedGram_witness_negative_iff_gap_pos",
    "norm_gramWitness_sq", "signedGram_witness_value", "norm_unitGramWitness",
    "gram_unit_rayleigh_value", "gram_operator_perturbation_negative",
    "gram_additional_component_negative",
)) + tuple(FS + "." + name for name in (
    "parallel_gap", "parallel_witness_zero", "parallel_signed_zero",
    "parallel_unit_norm_zero", "parallel_unit_not_unit", "zero_left_gap",
    "zero_left_witness", "zero_right_gap", "zero_right_witness",
    "parallel_receipt_rejected", "positive_receipt", "positive_witness",
    "positive_gap", "positive_gap_pos", "positive_norm_sq", "positive_unit_norm",
    "positive_signed_value", "background_nonnegative", "below_threshold",
    "at_threshold", "above_threshold", "background_above_value",
)) + (MASK + ".original_signed_negative_but_total_positive", BRIDGE + ".checked_gram")
NEGATIVES = {
    "zero_gap_strict_negative": (
        "signed (ev xQ) (ev parallelQ) < 0", "parallel_signed_zero"),
    "zero_gap_unit_norm": (
        "‖unitGramWitness (ev xQ) (ev parallelQ)‖ = 1", "parallel_unit_norm_zero"),
    "threshold_strict_negative": ("combined 2 < 0", "at_threshold"),
    "masked_full_form_negative": ("combined 4 < 0", "above_threshold"),
}


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def positive_probe(source):
    return source + "\n" + "".join(f"#check @{name}\n#print axioms {name}\n" for name in DECLS)


def negative_probe(positive, label):
    statement, rewrite = NEGATIVES[label]
    extra = (f"\nnamespace {FS}\nopen {NS}\nopen {BRIDGE}\n"
             "open scoped InnerProductSpace\n"
             f"theorem reject_{label} : {statement} := by\n"
             f"  rw [{rewrite}]\n  norm_num\nend {FS}\n")
    lines = extra.splitlines()
    first = len(positive.splitlines()) + 1
    start = next(i for i, line in enumerate(lines) if line.startswith("theorem reject_"))
    return positive + extra, (first + start, first + lines.index("  norm_num"))


def run_audit(root, output_dir, timeout=600):
    # Reuse the exact diagnostic and named axiom record checks validated by M-01.
    from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection, INVALID
    root, out = Path(root).resolve(), Path(output_dir).resolve()
    require(out != root and root not in out.parents, "evidence output must be outside checkout")
    out.mkdir(parents=True, exist_ok=False)
    report = {"status": "RUNNING", "scope": "E05_ALGEBRA_ONLY",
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
        paths = list(PROTECTED) + [FIXTURE, MODULE, "PermanssonResearch.lean", "lean-toolchain",
            "lake-manifest.json", "verification/research/test_e05_zero_gap.py",
            "verification/research/test_e05_zero_gap_lean.py"]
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
        # Compile tracked public source as well as importing the built module.
        code, log = execute("public_module", cmd + [str(root / MODULE)])
        require(code == 0 and not INVALID.search(log), "public proof failed: " + log[-2000:])
        source = (root / FIXTURE).read_bytes().decode("utf-8")
        positive = positive_probe(source)
        pos = out / "E05Positive.lean"
        pos.write_bytes(positive.encode("utf-8"))
        report["positive_probe_sha256"] = digest(pos.read_bytes())
        code, log = execute("positive", cmd + [str(pos)])
        require(code == 0 and not INVALID.search(log), "fixture proof failed: " + log[-3000:])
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
        print("E05_ZERO_GAP_CANDIDATE " + json.dumps(report, sort_keys=True), flush=True)


class E05ZeroGapLean(unittest.TestCase):
    def test_isolated_negative_probes(self):
        positive = positive_probe("-- synthetic source-layout test\n")
        self.assertEqual(len(DECLS), len(set(DECLS)))
        self.assertEqual(len(NEGATIVES), 4)
        for name, (statement, rewrite) in NEGATIVES.items():
            negative, (first, last) = negative_probe(positive, name)
            self.assertTrue(negative.startswith(positive))
            self.assertGreater(first, len(positive.splitlines()))
            block = negative.splitlines()[first - 1:last]
            self.assertEqual(block, [f"theorem reject_{name} : {statement} := by",
                                     f"  rw [{rewrite}]", "  norm_num"])

    def test_live_zero_gap_and_masking(self):
        timeout = int(os.environ.get("PERMANSSON_E05_CHECK_TIMEOUT", "600"))
        parent = Path(tempfile.mkdtemp(prefix="permansson-e05-", dir=os.environ.get("RUNNER_TEMP")))
        result = run_audit(ROOT, parent / "candidate", timeout)
        self.assertEqual(result["status"], "PASS_CANDIDATE_EXECUTION")
        self.assertEqual(set(result["negative_controls"]), set(NEGATIVES))
        self.assertEqual(len(result["axioms"]), len(DECLS))


if __name__ == "__main__":
    unittest.main()
