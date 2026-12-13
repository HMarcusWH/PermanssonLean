"""X-05 changes the update input alone, keeping the learner, action law and world fixed."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
NS = "PermanssonResearch.X1.WorldTimingProbe"
BRIDGE = "PermanssonResearch/X1/InterventionNumericalBridge.lean"
NUMERICS = "PermanssonResearch/X1/InterventionNumerics.lean"
NAMES = [f"{NS}.{name}" for name in ("original_entry", "original_atom", "mistimed_entry", "different_atoms")]
NAMES.append("PermanssonResearch.X1.protocol_atom_eq")


def probes():
    # Derive the variant from the original numerical definition, changing
    # only the input of next. Keep both occurrences of rates and pRep.
    text = (ROOT / NUMERICS).read_text(encoding="utf-8")
    begin = "def entry (learner restrain reset : Bool) (y z : Y) : ℚ :=\n"
    end = "\ntheorem baseline_entry"
    if text.count(begin) != 1 or text.count(end) != 1:
        raise ValueError("X1 entry definition changed")
    expression = text.split(begin, 1)[1].split(end, 1)[0]
    old = "next learner reset y a"
    if expression.count(old) != 1:
        raise ValueError("expected exactly one old-world update")
    wrong = expression.replace(old, "next learner reset (y.1, z.2) a")
    prefix = f"""import PermanssonResearch.X1.InterventionNumericalBridge
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace {NS}
open PermanssonResearch.X1 PermanssonResearch.X1.InterventionNumerics
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def mistimed (learner restrain reset : Bool) (y z : Y) : ℚ :=
{wrong}
def startState : Y := ((1,1),true)
def endState : Y := ((2,0),false)

theorem original_entry :
    entry true false false startState endState = 0 := by
  decide +kernel

theorem original_atom :
    (protocolModel .learner false false).inducedKernel startState {{endState}} = 0 := by
  rw [protocol_atom_eq]
  change ENNReal.ofReal (entry true false false startState endState : ℝ) = 0
  rw [original_entry]
  simp

theorem mistimed_entry :
    mistimed true false false startState endState = (7 / 80 : ℚ) := by
  decide +kernel

theorem different_atoms :
    (protocolModel .learner false false).inducedKernel startState {{endState}} ≠
      ENNReal.ofReal (mistimed true false false startState endState : ℝ) := by
  rw [original_atom, mistimed_entry, ne_eq, eq_comm, ENNReal.ofReal_eq_zero]
  norm_num

end {NS}
"""
    prefix += "".join(f"#check @{name}\n#print axioms {name}\n" for name in NAMES)
    extra = f"""namespace {NS}
theorem false_timing_equality :
    (protocolModel .learner false false).inducedKernel startState {{endState}} =
      ENNReal.ofReal (mistimed true false false startState endState : ℝ) := by
  rw [original_atom, mistimed_entry, eq_comm, ENNReal.ofReal_eq_zero]
  norm_num
end {NS}
"""
    lines = len(prefix.splitlines())
    return prefix, prefix + extra, (lines + 2, lines + len(extra.splitlines()) - 1)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run_audit(out):
    # The X1 diagnostic parser imports its data module as a sibling. Match
    # research discovery for this import only, including direct module runs.
    with patch.object(sys, "path", [str(Path(__file__).resolve().parent), *sys.path]):
        import test_x1_normalized_literal_mutation as audit

    out.mkdir(exist_ok=False)
    timeout = int(os.environ.get("PERMANSSON_X1_CHECK_TIMEOUT", "600"))
    observed = {"case_key": "original_45/X-05", "independent_acceptance": False, "status": "INCOMPLETE",
                "directory": str(out), "executions": {}}

    def execute(label, *args):
        log = out / (label + ".log")
        with log.open("xb") as stream:
            result = subprocess.run(["lake", "env", *args], cwd=ROOT, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=timeout)
        observed["executions"][label] = {"returncode": result.returncode, "log_sha256": digest(log)}
        return result.returncode, log.read_text(encoding="utf-8")

    def binding():
        head, tree = subprocess.check_output(
            ["git", "--no-replace-objects", "rev-parse", "HEAD", "HEAD^{tree}"], cwd=ROOT,
            timeout=30, text=True).splitlines()
        inputs = (BRIDGE, NUMERICS, "lean-toolchain", "lake-manifest.json",
                  "verification/research/test_historical_x05_lean_v2.py",
                  "verification/research/test_x1_normalized_literal_mutation.py")
        hashes = {path: digest(ROOT / path) for path in inputs}
        return {"checkout_head": head, "checkout_tree": tree, "inputs_sha256": hashes,
                "committed_bridge_and_entry": all(sha256(subprocess.check_output(
                    ["git", "--no-replace-objects", "show", head + ":" + path], cwd=ROOT, timeout=30)
                ).hexdigest() == hashes[path] for path in (BRIDGE, NUMERICS))}

    try:
        observed["source"] = binding()
        if not observed["source"]["committed_bridge_and_entry"]:
            raise ValueError("X-05 source differs from the committed bridge or entry")
        code, version = execute("version", "lean", "--version")
        if code != 0 or not re.search(r"version 4\.34\.0(?:\D|$)", version):
            raise RuntimeError("expected Lean 4.34.0: " + version[-1500:])
        observed["compiler_version"] = version.strip()
        code, prefix = execute("prefix", "lean", "--print-prefix")
        if code != 0:
            raise RuntimeError("compiler directory unavailable: " + prefix[-1500:])
        compiler = Path(prefix.strip().splitlines()[-1]) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        observed["compiler_sha256"] = digest(compiler)
        good, bad, span = probes()
        pos, neg = out / "WorldTiming.lean", out / "WrongWorldTiming.lean"
        pos.write_bytes(good.encode())
        neg.write_bytes(bad.encode())
        observed["probe_sha256"] = {"positive": digest(pos), "negative": digest(neg)}
        observed["negative_span"] = span
        code, log = execute("positive", str(compiler), str(pos))
        if code != 0 or audit.INVALID.search(log):
            raise RuntimeError("positive control failed: " + log[-2000:])
        observed["axioms"] = audit.check_axioms(log, NAMES)
        code, log = execute("negative", str(compiler), str(neg))
        if (not audit.semantic_rejection(code, log, span, neg)
                or re.search(r"timeout|allocation failed|resource exhausted|parser error", log, re.I)):
            raise RuntimeError("inconclusive or accepted negative probe: " + log[-2000:])
        if (binding() != observed["source"] or digest(compiler) != observed["compiler_sha256"]
                or pos.read_bytes() != good.encode() or neg.read_bytes() != bad.encode()):
            raise RuntimeError("X-05 inputs changed during replay")
        observed["status"] = "SEMANTIC_REJECTION_OBSERVED"
    finally:
        receipt = json.dumps(observed, sort_keys=True)
        (out / "receipt.json").write_text(receipt + "\n", encoding="utf-8")
        print("X05_TIMING " + receipt, flush=True)
    return observed


class WorldTiming(unittest.TestCase):
    def test_probe_changes_only_next_world_input(self):
        positive, negative, span = probes()
        self.assertEqual(positive.count("next learner reset (y.1, z.2) a"), 1)
        self.assertIn("rates learner restrain y", positive)
        self.assertIn("boolMass (pRep y.2 a) z.2", positive)
        self.assertIn("entry true false false startState endState = 0", positive)
        self.assertIn("mistimed true false false startState endState = (7 / 80 : ℚ)", positive)
        self.assertTrue(negative.startswith(positive))
        self.assertEqual(negative[len(positive):].count("theorem "), 1)
        self.assertNotIn("false_timing_equality", positive)
        self.assertGreater(span[0], len(positive.splitlines()))
        self.assertEqual(negative.splitlines()[span[0] - 1], "theorem false_timing_equality :")
        self.assertEqual(negative.splitlines()[span[1] - 1], "  norm_num")

    def test_x05_fixed_learner_false_world_timing_live_lean(self):
        parent = Path(tempfile.mkdtemp(prefix="permansson-x05-", dir=os.environ.get("RUNNER_TEMP")))
        observed = run_audit(parent / "timing")
        self.assertEqual(observed["status"], "SEMANTIC_REJECTION_OBSERVED")
