"""X1 R2-A01: real complete literal mutation, independent stochasticity proof.

Research discovery runs the live test. No absent compiler or environmental
failure is accepted as semantic rejection. Runtime outputs are candidate
execution observations; independent/authenticated acceptance is separate.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

from x1_normalized_literal_data import parse_literal, read_certificate, verify_mutation

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "PermanssonResearch/X1/ExactMatrixTables.lean"
CERTIFICATE = "research/paper_closures/spec/certificates/x1_exact_tables.json"
SIGNATURE = "def matrixData (learner restrain reset : Bool) : Fin 18 → Fin 18 → ℚ :=\n"
END = "\ndef matrix (learner restrain reset : Bool)"
NS = "PermanssonResearch.X1.InterventionNumerics.NormalizedLiteralMutation"
OLD = "    ![3/4, 1/4, "
NEW = "    ![1/2, 1/2, "
HEADER = "  | false, false, false => ![\n"
PROOFS = """
-- These checks use only the full changed literal array, not matrix_eq_entry.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mutant_nonnegative : ∀ (learner restrain reset : Bool) (i j : Fin 18),
    0 ≤ mutantData learner restrain reset i j := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mutant_normalized : ∀ (learner restrain reset : Bool) (i : Fin 18),
    (∑ j : Fin 18, mutantData learner restrain reset i j) = 1 := by
  decide +kernel

def mutantMatrix (learner restrain reset : Bool) (y z : Y) : ℚ :=
  mutantData learner restrain reset (stateIndex y) (stateIndex z)

theorem mutant_corner :
    mutantMatrix false false false ((0,0),false) ((0,0),false) = (1/2 : ℚ) := by
  norm_num [mutantMatrix, mutantData, stateIndex]

theorem mutant_entry_differs :
    mutantMatrix false false false ((0,0),false) ((0,0),false) ≠
      entry false false false ((0,0),false) ((0,0),false) := by
  rw [← matrix_eq_entry, mutant_corner, baseline_corner_literal]
  norm_num
"""
NEGATIVE = """
-- The only additional proposition is false, for the same typed states/flags.
theorem rejected_actual_entry :
    mutantMatrix false false false ((0,0),false) ((0,0),false) =
      entry false false false ((0,0),false) ((0,0),false) := by
  rw [← matrix_eq_entry, mutant_corner, baseline_corner_literal]
  norm_num
"""
NAMES = ["mutant_nonnegative", "mutant_normalized", "mutant_corner", "mutant_entry_differs"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
INVALID = re.compile(r"unknown (?:module|identifier|constant|tactic|namespace)|failed to (?:import|synthesize)|"
                     r"object file|file not found|syntax error|unexpected token|heartbeat|recursion depth|"
                     r"out of memory|timed out|stack overflow|declaration uses .sorry.", re.I)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def literal_block(source):
    if source.count(SIGNATURE) != 1 or source.count(END) != 1:
        raise ValueError("unexpected original literal declaration")
    return source.split(SIGNATURE, 1)[1].split(END, 1)[0]


def make_mutation(block):
    prefix = HEADER + OLD
    if block.count(prefix) != 1:
        raise ValueError("original target row not uniquely located")
    return block.replace(prefix, HEADER + NEW, 1)


def probe(block, negative=False):
    prefix = ("import PermanssonResearch.X1.ExactMatrixTables\n"
              "open scoped BigOperators\n"
              f"namespace {NS}\n"
              "open PermanssonResearch.X1 PermanssonResearch.X1.InterventionNumerics\n"
              "set_option autoImplicit false\n\n" + SIGNATURE.replace("matrixData", "mutantData")
              + block + "\n" + PROOFS)
    # Explicit names avoid inferring proof authority from source regexes.
    targets = [f"{NS}.{n}" for n in NAMES] + [
        "PermanssonResearch.X1.InterventionNumerics.matrix_eq_entry",
        "PermanssonResearch.X1.InterventionNumerics.matrix_atom_eq",
        "PermanssonResearch.X1.protocol_atom_eq"]
    audit = "".join(f"#check @{n}\n#print axioms {n}\n" for n in targets)
    positive = prefix + f"\nend {NS}\n" + audit
    if not negative:
        return positive, targets, None
    # Keep all positive source bytes and append an isolated negative theorem.
    extra = f"\nnamespace {NS}\nopen PermanssonResearch.X1 PermanssonResearch.X1.InterventionNumerics\n" + NEGATIVE + f"\nend {NS}\n"
    first = len(positive.splitlines()) + 1
    lines = extra.splitlines()
    start = lines.index("theorem rejected_actual_entry :")
    stop = lines.index("  norm_num")
    return positive + extra, targets, (first + start, first + stop)


def check_axioms(output, names):
    found = {}
    for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output, re.S):
        if name in found:
            raise ValueError("duplicate axiom record")
        found[name] = {a.strip() for a in raw.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        if name in found:
            raise ValueError("duplicate axiom record")
        found[name] = set()
    if set(found) != set(names) or any(v - ALLOWED for v in found.values()):
        raise ValueError("missing, extra or forbidden axiom record")
    return {k: sorted(v) for k, v in found.items()}


def semantic_rejection(code, output, span, expected_path="WrongNormalizedLiteral.lean"):
    # An ordinary Lean proof error exits 1. Signals, abnormal process exits,
    # and nonconclusive tactic failures cannot certify a false proposition.
    if code != 1 or INVALID.search(output):
        return False
    if re.search(r"did not reduce to .isTrue. or .isFalse.|Reduction got stuck|"
                 r"Tactic .decide. failed for proposition", output, re.I):
        return False
    headers = list(re.finditer(
        r"(?m)^(?:(?P<path>[^\r\n]+?):(?P<line>\d+):\d+: )?"
        r"(?P<kind>error|warning|info):[ \t]*", output))
    errors = [i for i, h in enumerate(headers) if h.group("kind") == "error"]
    if len(errors) != 1:
        return False
    i = errors[0]
    error = headers[i]
    path, line = error.group("path"), error.group("line")
    if path is None or line is None:
        return False
    if os.path.normcase(os.path.normpath(path)) != os.path.normcase(os.path.normpath(str(expected_path))):
        return False
    if not span[0] <= int(line) <= span[1]:
        return False
    end = headers[i + 1].start() if i + 1 < len(headers) else len(output)
    body = output[error.end():end].strip()
    # The only accepted diagnostic is the closed false goal left by norm_num
    # at the designated theorem. A message elsewhere cannot supply this goal.
    return re.fullmatch(r"unsolved goals[ \t]*\r?\n[ \t]*⊢ False", body) is not None

def run_audit(root, output_dir, timeout=600):
    """Execute in a real source checkout; retain raw probes/logs outside source."""
    root = Path(root).resolve()
    out = Path(output_dir).resolve()
    if out == root or root in out.parents:
        raise ValueError("evidence output must be outside checkout")
    out.mkdir(parents=True, exist_ok=False)
    report = {"status": "RUNNING", "independent_acceptance": False,
              "authenticated_ci_receipt": False, "executions": {}}

    def save():
        (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    def git(*args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", str(root), *args], timeout=30)

    def execute(label, args):
        result = subprocess.run(args, cwd=root, capture_output=True, timeout=timeout)
        raw = result.stdout + b"\n" + result.stderr
        (out / (label + ".out")).write_bytes(raw)
        report["executions"][label] = {"command": args, "returncode": result.returncode,
                                       "log_sha256": digest(raw)}
        save()
        return result.returncode, raw.decode("utf-8", errors="replace")

    def require(ok, reason):
        if not ok:
            raise RuntimeError(reason)

    try:
        require(not git("status", "--porcelain=v1", "--untracked-files=all").strip(), "dirty source checkout")
        report["head"] = git("rev-parse", "HEAD").decode().strip()
        report["tree"] = git("rev-parse", "HEAD^{tree}").decode().strip()
        report["ci_context_unverified"] = {k: os.environ.get(k) for k in
            ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB")}
        paths = [SOURCE, CERTIFICATE, "lean-toolchain", "lake-manifest.json",
                 "PermanssonResearch/X1/InterventionNumericalBridge.lean",
                 "research/paper_closures/x1_matrix_receipt.json",
                 "verification/research/generate_x1_matrix_tables.py",
                 "verification/research/x1_normalized_literal_data.py",
                 "verification/research/test_x1_normalized_literal_mutation.py"]
        report["sources"] = {}
        for path in paths:
            raw = (root / path).read_bytes()
            require(raw == git("show", "HEAD:" + path), "non-Git source bytes: " + path)
            report["sources"][path] = digest(raw)
        require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.34.0", "wrong Lean pin")
        manifest = json.loads((root / "lake-manifest.json").read_bytes())
        require(any(p.get("name") == "mathlib" and p.get("rev") == "5ed2965256430c3649e86755f9576b54eca72435"
                    for p in manifest["packages"]), "wrong mathlib pin")
        require(git("rev-parse", "HEAD:" + SOURCE).decode().strip() == "00dc4b1aa4a60f913a86113fa098f40ec16f6f5e",
                "original X1 source changed; rebaseline explicitly")
        require(git("rev-parse", "HEAD:" + CERTIFICATE).decode().strip() == "0fb1daab233777e1e1affe1be815c21fd72711c1",
                "original X1 certificate changed; rebaseline explicitly")
        raw_source = (root / SOURCE).read_bytes()
        original = literal_block(raw_source.decode("utf-8"))
        mutant = make_mutation(original)
        report["data"] = verify_mutation(read_certificate((root / CERTIFICATE).read_bytes()),
                                         parse_literal(original), parse_literal(mutant))
        report["literal_sha256"] = {"original": digest(original.encode()), "mutant": digest(mutant.encode())}
        positive, names, _ = probe(mutant)
        negative, _, span = probe(mutant, negative=True)
        require(negative.startswith(positive), "negative changed positive source")
        pos, neg = out / "NormalizedLiteral.lean", out / "WrongNormalizedLiteral.lean"
        pos.write_bytes(positive.encode()); neg.write_bytes(negative.encode())
        report["probe_sha256"] = {"positive": digest(pos.read_bytes()), "negative": digest(neg.read_bytes())}
        report["negative_span"] = span
        save()
        code, log = execute("render_check", [sys.executable, str(root / "verification/research/generate_x1_matrix_tables.py"), "--check"])
        require(code == 0, "canonical renderer failed: " + log[-1500:])
        command = ["lake", "env", "lean"]
        code, log = execute("compiler_version", command + ["--version"])
        require(code == 0 and re.search(r"version 4\.34\.0(?:\D|$)", log), "wrong measured compiler")
        code, log = execute("original", command + [str(root / SOURCE)])
        require(code == 0 and not INVALID.search(log), "original literal proof failed: " + log[-1500:])
        code, log = execute("positive", command + [str(pos)])
        require(code == 0 and not INVALID.search(log), "mutant stochasticity proof failed: " + log[-1500:])
        report["axioms"] = check_axioms(log, names)
        code, log = execute("negative", command + [str(neg)])
        require(semantic_rejection(code, log, span, neg), "not the intended negative: " + log[-1500:])
        report["negative_diagnostic"] = log[-3000:]
        require(git("rev-parse", "HEAD").decode().strip() == report["head"], "source head changed")
        require(all(digest((root / p).read_bytes()) == h for p, h in report["sources"].items()), "source bytes changed")
        require(not git("status", "--porcelain=v1", "--untracked-files=all").strip(), "source checkout changed")
        report["status"] = "PASS_CANDIDATE_EXECUTION"
        return report
    except Exception as exc:
        report.update(status="FAIL", error=str(exc))
        raise
    finally:
        save()
        print("X1_NORMALIZED_LITERAL_CANDIDATE " + json.dumps(report, sort_keys=True), flush=True)


class X1NormalizedLiteralMutation(unittest.TestCase):
    def test_actual_complete_literal_data(self):
        original = literal_block((ROOT / SOURCE).read_text(encoding="utf-8"))
        changed = make_mutation(original)
        result = verify_mutation(read_certificate((ROOT / CERTIFICATE).read_bytes()),
                                 parse_literal(original), parse_literal(changed))
        self.assertEqual(result["entries"], 2592)
        self.assertEqual(len(result["changed_entries"]), 2)
        with self.assertRaises(ValueError):
            verify_mutation(parse_literal(original), parse_literal(original), parse_literal(original))
        with self.assertRaises(ValueError):
            parse_literal(changed.replace(HEADER + NEW, HEADER + "    ![1/2, 1/4, ", 1))

    def test_independent_data_rejections(self):
        original = literal_block((ROOT / SOURCE).read_text(encoding="utf-8"))
        certificate = read_certificate((ROOT / CERTIFICATE).read_bytes())
        changed = make_mutation(original)
        # A second normalized edit is also rejected, despite valid row sums.
        other = "    ![0, 0, 3/4, 1/4, "
        self.assertIn(other, changed)
        with self.assertRaises(ValueError):
            verify_mutation(certificate, parse_literal(original),
                            parse_literal(changed.replace(other, "    ![0, 0, 1/2, 1/2, ", 1)))
        with self.assertRaises(ValueError):
            parse_literal(original.replace("  | false, true, false", "  | false, false, false", 1))
        cert = json.loads((ROOT / CERTIFICATE).read_bytes())
        cert["state_order"][0][0] = False  # Python bool must not masquerade as index zero.
        with self.assertRaises(ValueError):
            read_certificate(json.dumps(cert))
        with self.assertRaises(ValueError):
            read_certificate('{"state_order":[],"state_order":[]}')

    def test_probe_subject_and_axiom_records(self):
        original = literal_block((ROOT / SOURCE).read_text(encoding="utf-8"))
        positive, names, _ = probe(make_mutation(original))
        negative, other_names, span = probe(make_mutation(original), negative=True)
        self.assertTrue(negative.startswith(positive))
        self.assertEqual(names, other_names)
        self.assertEqual(len(names), len(set(names)))
        self.assertNotIn("rejected_actual_entry", positive)
        self.assertIn("rejected_actual_entry", negative)
        self.assertGreater(span[0], len(positive.splitlines()))
        negative_lines = negative.splitlines()
        self.assertEqual(negative_lines[span[0] - 1], "theorem rejected_actual_entry :")
        self.assertEqual(negative_lines[span[1] - 1], "  norm_num")
        self.assertNotIn("decide +kernel", negative_lines[span[0] - 1:span[1]])
        logs = "'a' depends on axioms: [propext]\n'b' does not depend on any axioms"
        self.assertEqual(check_axioms(logs, ["a", "b"]), {"a": ["propext"], "b": []})
        for invalid in (logs + "\n'a' does not depend on any axioms",
                        logs.replace("propext", "sorryAx"), logs.replace("'b'", "'c'")):
            with self.assertRaises(ValueError):
                check_axioms(invalid, ["a", "b"])

    def test_diagnostic_classifier(self):
        good = "WrongNormalizedLiteral.lean:10:2: error: unsolved goals\n⊢ False"
        self.assertTrue(semantic_rejection(1, good, (9, 12)))
        self.assertTrue(semantic_rejection(1, "info: earlier #check\n" + good +
                                           "\nwarning: manifest out of date", (9, 12)))
        self.assertTrue(semantic_rejection(1, good.replace("\n", "\r\n"), (9, 12)))
        for code, log, span in [
                (0, good, (9, 12)), (-9, good, (9, 12)), (2, good, (9, 12)),
                (1, good, (20, 22)), (1, good + "\nunknown identifier", (9, 12)),
                (1, good + "\nWrongNormalizedLiteral.lean:2:2: error: other", (9, 12)),
                (1, good + "\nOther.lean:3:1: error: other", (9, 12)),
                (1, "out of memory", (9, 12)), (1, good + "\nerror: other", (9, 12)),
                (1, good.replace("WrongNormalizedLiteral.lean", "/foreign/WrongNormalizedLiteral.lean"), (9, 12)),
                (1, good + "\n⊢ True", (9, 12)),
                (1, good.replace("⊢ False", "⊢ Falsehood"), (9, 12))]:
            with self.subTest(code=code, log=log, span=span):
                self.assertFalse(semantic_rejection(code, log, span))
        self.assertTrue(semantic_rejection(1, "/actual/" + good, (9, 12),
                                           "/actual/WrongNormalizedLiteral.lean"))
        self.assertFalse(semantic_rejection(1, "/foreign/" + good, (9, 12),
                                            "/actual/WrongNormalizedLiteral.lean"))

    def test_actual_ci_stuck_decision_is_not_rejection(self):
        # Run 46340016890, job 141589209593, attempt 1: exact diagnostic
        # header and principal message from the historical failed probe.
        path = ("/home/runner/work/_temp/permansson-x1-normalized-pf7lot8u/"
                "candidate/WrongNormalizedLiteral.lean")
        failed = (f"{path}:212:2: error: Tactic `decide` failed for proposition\n"
                  "  1 / 2 = 3 / 4\n"
                  "because its `Decidable` instance\n"
                  "  instDecidableEqRat (1 / 2) (3 / 4)\n"
                  "did not reduce to `isTrue` or `isFalse`.\n\n"
                  "Reduction got stuck at the `Decidable` instance\n")
        self.assertFalse(semantic_rejection(1, failed, (203, 215), path))
        self.assertFalse(semantic_rejection(1, failed + "⊢ False", (203, 215), path))

    def test_diagnostic_cannot_borrow_false_goal(self):
        prefix = "WrongNormalizedLiteral.lean:10:2: error: "
        for body in ("unsolved goals\n⊢ True\nwarning: unrelated\n⊢ False",
                     "unknown diagnostic\ninfo: unsolved goals\n⊢ False",
                     "unsolved goals\n⊢ False\n⊢ 1 = 2",
                     "Tactic `decide` proved that the proposition\n  1/2 = 3/4\nis false",
                     "unsolved goals\n⊢ Falsehood"):
            with self.subTest(body=body):
                self.assertFalse(semantic_rejection(1, prefix + body, (9, 12)))

    def test_complete_stochastic_mutation_live_lean(self):
        timeout = int(os.environ.get("PERMANSSON_X1_CHECK_TIMEOUT", "600"))
        parent = Path(tempfile.mkdtemp(prefix="permansson-x1-normalized-", dir=os.environ.get("RUNNER_TEMP")))
        result = run_audit(ROOT, parent / "candidate", timeout)
        self.assertEqual(result["status"], "PASS_CANDIDATE_EXECUTION")


if __name__ == "__main__":
    unittest.main()
