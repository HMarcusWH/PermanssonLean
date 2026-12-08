"""Audit the named research declarations under the repository's Lean axiom policy."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_a04_actual_four_process import check_exact_additive_root, check_research_root
from test_x1_normalized_literal_mutation import check_axioms

ROOT = Path(__file__).resolve().parents[2]
SCOPE = ROOT / 'research/post_v201/composition/native_finite_scope.v1.json'


class NativeProofTests(unittest.TestCase):
    def test_receiving_declarations_and_axioms(self):
        scope = json.loads(SCOPE.read_bytes())
        targets = scope['lean_declarations']
        self.assertEqual(len(targets), len(set(targets)))
        with tempfile.TemporaryDirectory() as tmp:
            driver = Path(tmp) / 'Audit.lean'
            driver.write_text(''.join('import ' + m + '\n' for m in scope['modules']) +
                              ''.join('#print axioms ' + n + '\n' for n in targets))
            result = subprocess.run(['lake', 'env', 'lean', str(driver)], cwd=ROOT, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(set(check_axioms(result.stdout, targets)), set(targets))

    def test_predecessor_imports_and_providers(self):
        scope = json.loads(SCOPE.read_bytes())
        base = scope['predecessor']
        def git(*args):
            return subprocess.check_output(['git', *args], cwd=ROOT)
        self.assertEqual(git('rev-parse', base + '^{tree}').decode().strip(), scope['predecessor_tree'])
        git('merge-base', '--is-ancestor', base, 'HEAD')
        current = (ROOT / 'PermanssonResearch.lean').read_bytes()
        old = git('show', base + ':PermanssonResearch.lean')
        old_imports = set(old.decode().splitlines())
        extra = [line for line in current.splitlines(keepends=True)
                 if line.startswith(b'import ') and line.decode().strip() not in old_imports]
        self.assertTrue(set(scope['modules']) <= {line[7:].decode().strip() for line in extra})
        check_exact_additive_root(current, old, extra)
        all_modules = {'.'.join(p.relative_to(ROOT).with_suffix('').parts)
                       for p in (ROOT / 'PermanssonResearch').rglob('*.lean')}
        check_research_root(current.decode(), all_modules)
        for path, blob in scope['provider_blobs'].items():
            self.assertEqual(git('rev-parse', base + ':' + path).decode().strip(), blob, path)
            self.assertEqual(git('hash-object', path).decode().strip(), blob, path)
