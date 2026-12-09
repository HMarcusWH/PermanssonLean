"""Whole-discovery Python diagnostic; no research qualification or compiler admission."""
import collections
import contextlib
import datetime
import hashlib
import importlib.metadata
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import time
import traceback
import unittest

OUT = Path(__file__).resolve().parent
ROOT = OUT / 'repo'
HEAD = 'e1c728db92fc7b2b85045e3c11516978bf111820'
TREE = '20c4c136259c9197f2e84eb661e5faff4259ecc1'
sys.path[:0] = [str(ROOT), str(ROOT / 'verification/research')]
os.chdir(ROOT)
for key in list(os.environ):
    if key.startswith(('LEAN', 'LAKE', 'ELAN', 'PERMANSSON', 'PYTHON', 'PIP_', 'GIT_', 'GITHUB_')) or key in ('LD_PRELOAD', 'LD_LIBRARY_PATH'):
        os.environ.pop(key)
os.environ.update(PATH=str(OUT / 'python-env/bin') + ':/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin:/usr/bin:/bin',
                  PYTHONDONTWRITEBYTECODE='1', PYTHONNOUSERSITE='1',
                  PIP_NO_INDEX='1', PIP_CONFIG_FILE=os.devnull,
                  PIP_FIND_LINKS='/tmp/permansson-wheelhouse-a09d0a56eafd',
                  PIP_DISABLE_PIP_VERSION_CHECK='1', PIP_NO_INPUT='1',
                  PERMANSSON_SOURCE_ROOT=str(ROOT))
sys.dont_write_bytecode = True

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def git(*args):
    return subprocess.check_output(['git', '-C', str(ROOT), *args]).decode().strip()

if git('rev-parse', 'HEAD') != HEAD or git('rev-parse', 'HEAD^{tree}') != TREE:
    raise SystemExit('Exact detached source identity changed before discovery')
if git('status', '--porcelain', '--untracked-files=all'):
    raise SystemExit('Research diagnostic must start from a clean detached clone')
if shutil.which('lean') is not None or shutil.which('lake') is not None:
    raise SystemExit('Python-only diagnostic PATH must not expose Lean/Lake')

class NativeCompilerBlocked(KeyboardInterrupt):
    pass

native_attempts = []
def audit(event, args):
    if event not in ('subprocess.Popen', 'os.exec', 'os.posix_spawn'):
        return
    executable = args[0]
    command = args[1] if len(args) > 1 else []
    candidates = [executable]
    if isinstance(command, (list, tuple)):
        candidates.extend(command)
    elif isinstance(command, str):
        try:
            candidates.extend(shlex.split(command))
        except ValueError:
            pass
    for candidate in candidates:
        if not isinstance(candidate, (str, bytes, os.PathLike)):
            continue
        try:
            path = Path(os.fsdecode(candidate))
            if path.name not in ('lean', 'lake'):
                continue
            if not path.is_absolute():
                found = shutil.which(str(path))
                if found is None:
                    continue
                path = Path(found)
            if path.is_file() and path.open('rb').read(4) == b'\x7fELF':
                attempt = {'event': event, 'executable': str(path.resolve()),
                           'command': list(map(str, command)) if isinstance(command, (list, tuple)) else str(command),
                           'status': 'BLOCKED_BEFORE_EXECUTION'}
                native_attempts.append(attempt)
                (OUT / 'native-compiler-attempt.json').write_text(json.dumps(attempt, indent=2) + '\n')
                raise NativeCompilerBlocked('Real absolute Lean/Lake compiler encountered in Python-only diagnostic')
        except (OSError, ValueError):
            continue

sys.addaudithook(audit)
start = time.monotonic()
report = {
    'format': 'Permansson.ResearchPythonDiagnostic.v1',
    'status': 'RUNNING',
    'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source': {'commit': HEAD, 'tree': TREE, 'clean_before': True, 'checkout': str(ROOT)},
    'runner_sha256': sha(__file__),
    'interpreter': {'path': sys.executable, 'resolved_path': str(Path(sys.executable).resolve()),
                    'sha256': sha(Path(sys.executable).resolve()), 'version': sys.version},
    'environment_record_sha256': sha(OUT / 'python-environment.json'),
    'environment': {key: os.environ[key] for key in ('PATH', 'PIP_NO_INDEX', 'PIP_FIND_LINKS', 'PIP_CONFIG_FILE', 'PERMANSSON_SOURCE_ROOT')},
    'compiler_on_path': {'lean': shutil.which('lean'), 'lake': shutil.which('lake')},
    'expected_discovery_reference_count': 3054,
    'discovered': [], 'outcomes': {}, 'events': [], 'loader_errors': [],
    'native_compiler_attempts': native_attempts,
    'research_full_gate': False, 'receiving_lean': False, 'qualification_authority': False,
    'aggregate_provider_admission': False, 'review_approval': False, 'release_authorized': False,
}
def save():
    (OUT / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
save()
real_stdout = sys.stdout
events = (OUT / 'method-events.jsonl').open('w', encoding='utf-8')

def flatten(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from flatten(test)
        else:
            yield test

class Recorder(unittest.TextTestResult):
    def event(self, test, outcome, details=None):
        identifier = test.id()
        event = {'test_id': identifier, 'outcome': outcome, 'elapsed_seconds': round(time.monotonic() - start, 3)}
        if details is not None:
            event['details'] = details
        events.write(json.dumps(event) + '\n'); events.flush()
        report['events'].append(event)
        if identifier in report['outcomes']:
            if report['outcomes'][identifier] not in ('FAIL', 'ERROR', 'UNEXPECTED_SUCCESS'):
                report['outcomes'][identifier] = outcome
        else:
            report.setdefault('fixture_or_loader_outcomes', {})[identifier] = outcome
    def startTest(self, test):
        super().startTest(test)
        self.event(test, 'RUNNING')
    def stopTest(self, test):
        super().stopTest(test)
        if self.testsRun % 100 == 0:
            count = dict(collections.Counter(report['outcomes'].values()))
            print(json.dumps({'ran': self.testsRun, 'outcomes': count}), file=real_stdout, flush=True)
            save()
    def addSuccess(self, test):
        super().addSuccess(test); self.event(test, 'PASS')
    def addFailure(self, test, err):
        super().addFailure(test, err); self.event(test, 'FAIL', self._exc_info_to_string(err, test))
    def addError(self, test, err):
        super().addError(test, err); self.event(test, 'ERROR', self._exc_info_to_string(err, test))
    def addSkip(self, test, reason):
        super().addSkip(test, reason); self.event(test, 'SKIPPED', reason)
    def addExpectedFailure(self, test, err):
        super().addExpectedFailure(test, err); self.event(test, 'EXPECTED_FAILURE', self._exc_info_to_string(err, test))
    def addUnexpectedSuccess(self, test):
        super().addUnexpectedSuccess(test); self.event(test, 'UNEXPECTED_SUCCESS')
    def addSubTest(self, test, subtest, err):
        super().addSubTest(test, subtest, err)
        if err is not None:
            self.event(test, 'FAIL', {'subtest': str(subtest), 'traceback': self._exc_info_to_string(err, test)})

result = None
try:
    with (OUT / 'research-tests.log').open('w', encoding='utf-8') as log:
        with contextlib.redirect_stdout(log), contextlib.redirect_stderr(log):
            loader = unittest.TestLoader()
            suite = loader.discover(str(ROOT / 'verification/research'), pattern='test_*.py')
            methods = list(flatten(suite))
            identifiers = [test.id() for test in methods]
            report['discovered'] = identifiers
            report['outcomes'] = dict.fromkeys(identifiers, 'NOT_EXECUTED')
            report['loader_errors'] = list(loader.errors)
            report['discovery_count'] = len(identifiers)
            report['unique_discovery_count'] = len(set(identifiers))
            save()
            print(json.dumps({'discovered': len(identifiers), 'unique': len(set(identifiers)), 'loader_errors': len(loader.errors)}), file=real_stdout, flush=True)
            if len(identifiers) != len(set(identifiers)):
                raise RuntimeError('Duplicate discovered test identities')
            result = unittest.TextTestRunner(stream=log, resultclass=Recorder, verbosity=2).run(suite)
            report['tests_run'] = result.testsRun
            report['status'] = 'PYTHON_DIAGNOSTIC_COMPLETED'
except NativeCompilerBlocked as exc:
    report.update(status='BLOCKED_NATIVE_COMPILER_ATTEMPT', stopped_reason=str(exc))
except BaseException as exc:
    report.update(status='DIAGNOSTIC_ABORTED', stopped_reason=f'{type(exc).__name__}: {exc}', exception=traceback.format_exc())
finally:
    events.close()
    report['elapsed_seconds'] = round(time.monotonic() - start, 3)
    report['finished_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    report['outcome_counts'] = dict(collections.Counter(report['outcomes'].values()))
    report['source_after'] = {'commit': git('rev-parse', 'HEAD'), 'tree': git('rev-parse', 'HEAD^{tree}'),
                              'status_porcelain': git('status', '--porcelain', '--untracked-files=all')}
    report['log_sha256'] = sha(OUT / 'research-tests.log')
    report['method_events_sha256'] = sha(OUT / 'method-events.jsonl')
    save()
    print(json.dumps({key: report.get(key) for key in ('status', 'discovery_count', 'tests_run', 'outcome_counts', 'elapsed_seconds', 'stopped_reason')}, indent=2), file=real_stdout, flush=True)
