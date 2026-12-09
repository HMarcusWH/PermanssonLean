"""Compile a checked-in semantic probe and check each reported transitive axiom set."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[2]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_source(test, relative_path):
    probe = ROOT / "verification" / "research" / relative_path
    run = subprocess.run(["lake", "env", "lean", str(probe)], cwd=ROOT, timeout=900,
                         capture_output=True, text=True)
    log = run.stdout + run.stderr
    test.assertEqual(run.returncode, 0, log)
    test.assertNotIn("sorryAx", log)
    for name in re.findall(r"^#print axioms ([\w.]+)$", probe.read_text(), re.M):
        match = re.search(rf"'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", log)
        test.assertIsNotNone(match, f"Missing transitive axiom report for {name}\n{log}")
        if match.group(1):
            test.assertLessEqual({a.strip() for a in match.group(1).split(",")}, ALLOWED_AXIOMS)
