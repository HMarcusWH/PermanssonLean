"""Elaborate the receiving declarations and check their reported axiom sets."""
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def _compile(text):
    with tempfile.TemporaryDirectory(dir=ROOT/".lake") as directory:
        path = Path(directory)/"Audit.lean"
        path.write_text(text, encoding="utf-8")
        return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, capture_output=True,
                              text=True, timeout=900)


def reject(test, body):
    run = _compile(body)
    output = run.stdout + run.stderr
    test.assertNotEqual(run.returncode, 0)
    test.assertIn("type mismatch", output.lower(), output[-4000:])
    for other in ("unknown identifier", "unknown module", "object file", "sorryAx", "heartbeat"):
        test.assertNotIn(other, output, output[-4000:])


def verify(test, imports, declarations):
    text = "".join(f"import {m}\n" for m in imports)
    text += "".join(f"#check {d}\n#print axioms {d}\n" for d in declarations)
    run = _compile(text)
    output = run.stdout + run.stderr
    test.assertEqual(run.returncode, 0, output[-6000:])
    for decl in declarations:
        test.assertIn(decl, output)
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    test.assertNotIn("sorryAx", output)
    for row in reports:
        test.assertLessEqual({a.strip() for a in row.split(",") if a.strip()},
                             {"propext","Classical.choice","Quot.sound"})
