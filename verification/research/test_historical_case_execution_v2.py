"""Synthetic parser controls, never a substitute for the live 259-name export."""
import json
from pathlib import Path
import tempfile
import unittest

from verification.research import historical_case_dossier_v2 as h
from verification.research import historical_case_execution_v2 as e


class HistoricalExecutionControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.dossier = h.build_dossier()
        owners = {(row['source'], row['declaration']) for case in cls.dossier['cases']
                  for row in case['historical_required_declarations']}
        cls.transcript = ''.join(
            'PERMANSSON_TYPE_BEGIN ' + name + '\n' + name + ' : True\n' +
            "'" + name + "' does not depend on any axioms\n" +
            'PERMANSSON_TYPE_END ' + name + '\n' for _, name in sorted(owners))
        cls.names = sorted({path[:-5].replace('/', '.') for path, _ in owners})

    def raw(self, names=None):
        return (self.transcript + e.IMPORT_PREFIX +
                json.dumps(self.names if names is None else names) + '\n').encode()

    def test_exact_complete_probe_preserves_all_historical_targets(self):
        source = e.probe(self.dossier)
        self.assertEqual(source.count('#check @'), 259)
        self.assertEqual(source.count('#print axioms '), 259)
        self.assertEqual(source.count(e.IMPORT_PREFIX), 1)
        self.assertIn('env.header.moduleNames.map Name.toString', source)

    def test_parser_alone_does_not_authenticate_execution(self):
        parsed, names = e.parse_observation(self.raw(), self.dossier)
        self.assertEqual(names, self.names)
        self.assertEqual(len(parsed['declarations']), 259)
        self.assertFalse(parsed['kernel_execution_authenticated'])
        self.assertFalse(parsed['independent_case_accepted'])

    def test_missing_duplicate_or_reordered_closure_fails(self):
        raw = self.raw()
        invalid = [self.transcript.encode(), raw + b'warning: after probe\n',
                   (e.IMPORT_PREFIX + '[]\n').encode() + raw,
                   self.raw([]), self.raw(self.names + [self.names[0]]),
                   self.raw(['../../untrusted']), self.raw([7])]
        for value in invalid:
            with self.subTest(value=value[-100:]), self.assertRaises((h.DossierError, TypeError)):
                e.parse_observation(value, self.dossier)

    def test_truncated_or_unsafe_type_cannot_pass_live_parser(self):
        for changed in (self.raw().replace(b' : True', b' : ...', 1),
                        self.raw().replace(b'does not depend on any axioms',
                                           b'depends on axioms: [sorryAx]', 1)):
            with self.assertRaises(h.DossierError):
                e.parse_observation(changed, self.dossier)

    def test_output_must_be_new_and_detached_before_any_compiler_execution(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(h.DossierError, 'new detached output'):
                e.execute(head='a'*40, tree='b'*40, compiler=Path('/missing/compiler'),
                          compiler_sha256='c'*64, output=Path(tmp))
        with self.assertRaisesRegex(h.DossierError, 'new detached output'):
            e.execute(head='a'*40, tree='b'*40, compiler=Path('/missing/compiler'),
                      compiler_sha256='c'*64, output=e.q.ROOT/'untracked-observation')


if __name__ == '__main__':
    unittest.main()
