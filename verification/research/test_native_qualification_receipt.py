"""Emit the integrated qualification receipt in the existing, source-bound Research Lean job."""
import json
import os
from types import SimpleNamespace
from unittest.mock import Mock
import unittest


class NativeQualificationContextTests(unittest.TestCase):
    def test_replay_compares_actual_tree_and_frozen_test_inventory(self):
        from verification.integrity.ci_context import REPOSITORY
        from verification.integrity.policy import ACCEPTED_RELEASE
        from verification.research.composition.native_qualification import FORMAT, replay_context
        base, head, synthetic, tree = (c * 40 for c in 'abcd')
        digest = '0' * 64
        repo = Mock()
        repo.commit.return_value = SimpleNamespace(tree=tree, parents=(base, head))
        context = SimpleNamespace(checked_tree=tree, event='local')
        evidence = {'format': FORMAT, 'scope_sha256': digest, 'numeric_and_receiving_lean': 'PASS',
                    'mandatory_tests': ['case'], 'tests_run': 1, 'log_sha256': digest,
                    'build_log_sha256': digest, 'context': {'event': 'pull_request', 'run_id': 1,
                    'repository': REPOSITORY, 'accepted_release': ACCEPTED_RELEASE,
                    'head_sha': head, 'base_sha': base, 'checked_sha': synthetic,
                    'checked_tree': tree, 'run_attempt': 1, 'pr_number': 152, 'event_sha256': digest}}
        compared = replay_context(repo, context, evidence, head, digest, ['case'])
        self.assertTrue(compared['same_tree'])
        self.assertFalse(compared['actual_main_push'])
        with self.assertRaises(ValueError):
            replay_context(repo, context, evidence, head, digest, ['another'])
        context.checked_tree = 'f' * 40
        with self.assertRaises(ValueError):
            replay_context(repo, context, evidence, head, digest, ['case'])

    @unittest.skipUnless(os.environ.get('GITHUB_ACTIONS') == 'true', 'requires a real GitHub event')
    def test_ci_qualification(self):
        from verification.research.composition.native_qualification import qualify
        result = qualify()
        self.assertIn(result['context']['event'], ('push', 'pull_request'))
        print('NATIVE_FINITE_QUALIFICATION ' + json.dumps(result, sort_keys=True), flush=True)
