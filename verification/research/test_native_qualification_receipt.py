"""Emit the integrated qualification receipt in the existing, source-bound Research Lean job."""
import json
import os
from pathlib import Path
import unittest


class NativeQualificationContextTests(unittest.TestCase):
    def test_ci_qualification(self):
        from verification.research.composition.native_qualification import FORMAT, qualify
        if os.environ.get('GITHUB_ACTIONS') != 'true':
            # Local replay is available directly through the qualification entry point.
            self.assertEqual(FORMAT, 'Permansson.Research.NativeFiniteQualification.v1')
            return
        result = qualify()
        self.assertIn(result['context']['event'], ('push', 'pull_request'))
        print('NATIVE_FINITE_QUALIFICATION ' + json.dumps(result, sort_keys=True), flush=True)
