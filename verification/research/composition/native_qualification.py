"""Build and run the frozen research scope on a clean checkout; emit a source-bound report."""
from dataclasses import asdict
from hashlib import sha256
import io
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
TESTS = ROOT / 'verification/research'
SCOPE = ROOT / 'research/post_v201/composition/native_finite_scope.v1.json'
FORMAT = 'Permansson.Research.NativeFiniteQualification.v1'


def replay_context(repo, context, candidate, expected_head, scope_hash, mandatory):
    """Compare an operator-supplied successful PR report against actual Git objects."""
    from verification.integrity.ci_context import require_pr_acceptance
    from verification.integrity.git_objects import full_oid
    if candidate.get('format') != FORMAT or candidate.get('scope_sha256') != scope_hash or (
        candidate.get('numeric_and_receiving_lean') != 'PASS'
    ):
        raise ValueError('candidate report does not qualify this scope')
    if (candidate.get('mandatory_tests') != mandatory or type(candidate.get('tests_run')) is not int or
            candidate['tests_run'] != len(mandatory) or not all(
                isinstance(candidate.get(k), str) and re.fullmatch(r'[0-9a-f]{64}', candidate[k])
                for k in ('build_log_sha256', 'log_sha256'))):
        raise ValueError('candidate lacks the complete scoped test and build evidence')
    observed = candidate['context']
    head = full_oid(expected_head)
    base, synthetic = full_oid(observed['base_sha']), full_oid(observed['checked_sha'])
    require_pr_acceptance(observed, head=head, base=base, synthetic=synthetic)
    pr_merge = repo.commit(synthetic)
    if pr_merge.parents != (base, head) or pr_merge.tree != observed['checked_tree']:
        raise ValueError('candidate report differs from synthetic PR Git objects')
    if context.checked_tree != pr_merge.tree:
        raise ValueError('candidate tree differs from replay tree')
    return {'pr_number': observed['pr_number'], 'qualified_head': head, 'synthetic': synthetic,
            'candidate_tree': pr_merge.tree, 'same_tree': True,
            'actual_main_push': context.event == 'push', 'report_origin': 'OPERATOR_SUPPLIED'}


def qualify(candidate=None, expected_head=None):
    from verification.integrity.ci_context import capture_context
    from verification.integrity.git_objects import GitRepo
    repo = GitRepo(ROOT)
    try:
        def source():
            if repo.run('status', '--porcelain=v1', '--untracked-files=normal'):
                raise ValueError('qualification requires a clean source checkout')
            head = repo.run('rev-parse', 'HEAD').strip().decode()
            return capture_context(repo, head, os.environ.get('GITHUB_EVENT_PATH'))
        context = source()
        scope_bytes = SCOPE.read_bytes()
        scope_hash = sha256(scope_bytes).hexdigest()
        scope = json.loads(scope_bytes)
        if (candidate is None) != (expected_head is None):
            raise ValueError('supply both a candidate report and its independently selected PR head')
        comparison = (replay_context(repo, context, candidate, expected_head, scope_hash, scope['mandatory_tests'])
                      if candidate is not None else None)
        # Let Lake rebuild the source closure under the pinned toolchain before any
        # generated theorem driver imports an olean. Keep full build output on stderr.
        with tempfile.TemporaryFile() as build_log:
            command = ['lake', 'build', *('+' + m + ':olean' for m in scope['modules'])]
            proc = subprocess.run(command, cwd=ROOT, stdout=build_log, stderr=subprocess.STDOUT)
            build_log.seek(0)
            stamp = sha256()
            for chunk in iter(lambda: build_log.read(65536), b''):
                stamp.update(chunk)
                sys.stderr.write(chunk.decode('utf-8', 'replace'))
            proc.check_returncode()
        sys.path.insert(0, str(TESTS))
        suite = unittest.defaultTestLoader.loadTestsFromNames(scope['mandatory_tests'])
        if suite.countTestCases() != len(scope['mandatory_tests']):
            raise ValueError('qualification inventory mismatch')
        log = io.StringIO()
        result = unittest.TextTestRunner(stream=log, verbosity=2).run(suite)
        sys.stderr.write(log.getvalue())
        if not result.wasSuccessful() or result.skipped or result.expectedFailures:
            raise ValueError('mandatory tests did not all pass')
        if source() != context:
            raise ValueError('source changed during execution')
        return {'format': FORMAT, 'scope_sha256': scope_hash, 'context': asdict(context),
                'compared_candidate': comparison, 'build_log_sha256': stamp.hexdigest(),
                'mandatory_tests': scope['mandatory_tests'], 'tests_run': result.testsRun,
                'log_sha256': sha256(log.getvalue().encode()).hexdigest(),
                'numeric_and_receiving_lean': 'PASS', 'independent_acceptance': False}
    finally:
        repo.close()


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--qualified-head', help='expected head commit for the supplied PR evidence')
    parser.add_argument('--candidate-report', type=Path, help='previous successful PR qualification report')
    args = parser.parse_args()
    candidate = json.loads(args.candidate_report.read_bytes()) if args.candidate_report else None
    print(json.dumps(qualify(candidate, args.qualified_head), sort_keys=True))
