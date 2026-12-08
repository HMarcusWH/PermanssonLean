"""Integrated numerical, substitution, isolation and publication regressions."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
import json
import signal
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / 'apps/permansson/application-successor/src'
sys.path[:0] = [str(ROOT), str(APP)]

from permansson_app.budget import DEFAULT
from permansson_app.errors import AppError
from permansson_app.identity import canonical_bytes
from verification.research.composition.complete_belief import check_complete, propose_complete
from verification.research.composition.native_example import example
from verification.research.composition.native_graph import SharedWork, execute, parse, verify
from verification.research.composition.native_run import _bounded_worker, run
from test_composition_belief_feasibility import fixture
from test_composition_belief_feasibility_provider import request as sparse_request


class NativeGraphTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = canonical_bytes(example())
        cls.wire, cls.report = execute(cls.raw)

    def test_dag_end_to_end(self):
        receipt = json.loads(self.wire)
        self.assertEqual(self.report['upstream_checked_nodes'], 14)
        self.assertEqual(self.report['checked_role'], 'k0')
        self.assertEqual(receipt['belief']['optimum'], '1')
        self.assertEqual(receipt['residence'], {'first_entry': '1', 'retryable': '1',
                                               'terminal_joint_law': ['1', '0', '0']})
        self.assertEqual(receipt['belief']['gain'], '0')

    def test_receiver_binds_role_and_own_inputs(self):
        obj = example()
        obj['coarse_role'] = 'a1'
        with self.assertRaises(AppError):
            parse(canonical_bytes(obj))
        for key, value in [('duration', False), ('deadline', 2), ('target_states', [['foreign', 'x']])]:
            with self.subTest(key=key), self.assertRaises(AppError):
                changed = example()
                changed['residence'][key] = value
                parse(canonical_bytes(changed))

    def test_reject_rehashed_parent_and_promoted_or_foreign_result(self):
        for section in ('edges', 'residence', 'belief', 'quotient_receipt', 'independent_acceptance'):
            receipt = json.loads(self.wire)
            if section == 'edges':
                receipt['edges']['belief_source']['coarse_role'] = 'k1'
            elif section == 'residence':
                receipt[section]['retryable'] = '0'
            elif section == 'belief':
                receipt[section]['selected_terminal_law'].reverse()
            elif section == 'quotient_receipt':
                node = receipt[section]['nodes'][0]
                node['receipt_sha256'] = '0'*64
                receipt['edges']['belief_source']['receipt_sha256'] = node['receipt_sha256']
            else:
                receipt[section] = True
            with self.subTest(section=section), self.assertRaises(AppError):
                verify(self.raw, canonical_bytes(receipt), SharedWork())

    def test_negative_zero_absence_and_undefined_blind(self):
        for kwargs, observed, blind in [({}, '-1', '-1'), ({'reward': 0}, '0', '0'),
                                        ({'reveal': True, 'mixed': True}, '-1', None),
                                        ({'mixed': True}, None, None)]:
            req = sparse_request(fixture(**kwargs))
            provider = propose_complete(req)
            result = check_complete(req, provider)
            self.assertEqual((result['optimum'], result['blind']), (observed, blind))
            self.assertEqual(result['gain'], '0' if blind is not None else None)

    def test_integrated_missing_blind_and_absent_policy(self):
        request = example()
        for model in request['quotient']['coarse_models'].values():
            menus = {'x0': ['a0', 'a1'], 'x1': ['a0'], 'x2': ['a1']}
            for row in model['feasible']:
                row['actions'] = menus[row['x']]
            for row in model['alpha']:
                if row['x'] != 'x0':
                    row['weights'] = {a: str(int(a in menus[row['x']])) for a in ('a0', 'a1')}
            for name in ('P', 'U'):
                model[name] = [row for row in model[name] if row['a'] in menus[row['x']]]
        belief = request['belief']
        belief['model'] = request['quotient']['coarse_models'][request['coarse_role']]
        belief['horizon'] = 1
        request['residence']['duration'] = 0
        for row in belief['prior']:
            row['mass'] = '0' if row['x'] == 'x0' else '1/2'
        for row in belief['terminal_rewards']:
            row['value'] = '-1'
        hidden, _ = execute(canonical_bytes(request))
        absent = json.loads(hidden)
        self.assertIsNone(absent['belief_receipt'])
        self.assertIsNone(absent['belief']['optimum'])
        self.assertIsNone(absent['residence'])
        for row in belief['likelihoods']:
            reveal = row['x'] == 'x2'
            row['weights'] = {'read': str(int(reveal)), 'other': str(int(not reveal)), 'impossible': '0'}
        seen, _ = execute(canonical_bytes(request))
        observed = json.loads(seen)
        self.assertEqual(observed['belief']['optimum'], '-1')
        self.assertIsNone(observed['belief']['blind'])
        self.assertIsNone(observed['belief']['gain'])
        self.assertEqual(observed['residence']['terminal_joint_law'], observed['belief']['selected_terminal_law'])

    def test_both_passes_share_arithmetic_ceiling(self):
        work = self.report['shared_work_units']
        with self.assertRaises(AppError):
            execute(self.raw, work - 1)
        self.assertEqual(execute(self.raw, work)[0], self.wire)


@unittest.skipUnless(sys.platform == 'linux', 'qualified worker is Linux-only')
class NativeWorkerTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)
        self.source = self.directory / 'request.json'
        self.output = self.directory / 'result.json'
        self.source.write_bytes(canonical_bytes(example()))

    def test_atomic_publication_and_racing_retry(self):
        def attempt():
            try:
                report = run(self.source, self.output)
                import hashlib
                self.assertEqual(report['receipt_sha256'], hashlib.sha256(self.output.read_bytes()).hexdigest())
                self.assertEqual(report['receipt_bytes'], self.output.stat().st_size)
                self.assertGreater(report['cpu_us'], 0)
                self.assertGreater(report['peak_rss_bytes'], 0)
                self.assertLessEqual(report['shared_work_units'], report['work_limit'])
                return True
            except FileExistsError:
                return False
        with ThreadPoolExecutor(max_workers=2) as pool:
            self.assertCountEqual(list(pool.map(lambda _: attempt(), range(2))), [True, False])
        wire = self.output.read_bytes()
        self.assertEqual(verify(self.source.read_bytes(), wire, SharedWork())['checked_role'], 'k0')
        self.assertEqual(sorted(self.directory.iterdir()), sorted((self.output, self.source)))

    def test_exhaustion_leaves_no_artifact(self):
        for kwargs in ({'limits': replace(DEFAULT, stream_bytes=64)},
                       {'limits': replace(DEFAULT, output_bytes=64)},
                       {'limits': replace(DEFAULT, memory_bytes=4096)}, {'work_limit': 5}):
            with self.subTest(kwargs=kwargs), self.assertRaises((AppError, OSError)):
                run(self.source, self.output, **kwargs)
            self.assertEqual(list(self.directory.iterdir()), [self.source])

    def test_cpu_and_wall_deadlines(self):
        with tempfile.TemporaryFile() as stage:
            code, _ = _bounded_worker([sys.executable, '-c', 'while True: pass'],
                                   replace(DEFAULT, cpu_seconds=1), stage)
            self.assertIn(code, (-signal.SIGKILL, -signal.SIGXCPU))
            with self.assertRaises(subprocess.TimeoutExpired):
                _bounded_worker([sys.executable, '-c', 'import time; time.sleep(60)'],
                                replace(DEFAULT, wall_seconds=1), stage)

    def test_cancellation_during_worker_wait_removes_staging(self):
        with patch('verification.research.composition.native_run.select.select', side_effect=KeyboardInterrupt):
            with self.assertRaises(KeyboardInterrupt):
                run(self.source, self.output)
        self.assertEqual(list(self.directory.iterdir()), [self.source])

    def test_no_descendants_after_filter(self):
        code = ('from verification.research.composition.native_run import _single_worker; '
                'import os; _single_worker(); os.fork()')
        p = subprocess.run([sys.executable, '-B', '-c', code], cwd=ROOT, capture_output=True)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn(b'Operation not permitted', p.stderr)

    def test_invalid_limits_or_nonregular_input(self):
        link = self.directory / 'link'
        link.symlink_to(self.source)
        with self.assertRaises(AppError):
            run(link, self.output)
        with self.assertRaises(AppError):
            run(self.source, self.output, limits=replace(DEFAULT, cpu_seconds=True))
        self.assertFalse(self.output.exists())
