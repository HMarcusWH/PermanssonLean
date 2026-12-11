"""Observe unchanged PR155 installed qualification using a discovered real CPython."""
import datetime
import json
from pathlib import Path
import sys

RECEIVER = Path('/workspace/scratch/a09d0a56eafd/PermanssonLean')
sys.path.insert(0, str(RECEIVER))
from verification.research import unified_installed_qualification as q

ANCHOR = Path('/workspace/scratch/9f5573ad521c/anchors/pr155')
BASE = Path('/tmp/permansson-artifact-observation-25e73d1b/historical')
BUILD = BASE / 'build'
OUT = BASE / 'linux-cpython-3.13.18'
LOG = BASE / 'linux-cpython-3.13.18.log'
REPORT = BASE / 'linux-cpython-3.13.18.supplement.json'
RUNTIME_PROBE = Path('/tmp/permansson-python313-runtime-observation-v_lshlv1')
PYTHON = Path('/home/agent/.local/share/uv/python/cpython-3.13.18-linux-x86_64-gnu/bin/python3.13')
RUNTIME_ROOT = PYTHON.parent.parent
CHECKER = ANCHOR / 'verification/application_successor/check_installed_package.py'
WHEELHOUSE = Path('/tmp/permansson-wheelhouse-a09d0a56eafd')

if OUT.exists() or LOG.exists() or REPORT.exists():
    raise SystemExit('Separate supplemental output already exists; refusing to overwrite it')
probe = q.decode((RUNTIME_PROBE / 'observation.json').read_bytes())
if probe['default_standard_library_venv_bootstrap'] != 'PASS' or not probe['runtime_unchanged']:
    raise SystemExit('Actual standard-library venv bootstrap must pass first')
source = q.source_identity(ANCHOR, q.ANCHOR, q.ANCHOR_TREE, historical=True)
checker_hash = q.digest(CHECKER)
runtime_files = probe['files']
for path, pin in runtime_files.items():
    if q.digest(RUNTIME_ROOT / path) != pin['sha256']:
        raise SystemExit(f'Runtime file changed since observed default bootstrap: {path}')
build_pins = {str(p.relative_to(BUILD)): q.digest(p)
              for p in sorted(BUILD.rglob('*')) if p.is_file()}
wheelhouse_pins = {p.name: q.digest(p) for p in sorted(WHEELHOUSE.iterdir()) if p.is_file()}
command = [PYTHON, '-B', CHECKER, '--repo', ANCHOR, '--build', BUILD, '--output', OUT]
report = {
    'format': 'Permansson.HistoricalPythonPatchSupplement.v1',
    'status': 'RUNNING',
    'started_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source': source,
    'runtime_observation_path': str(RUNTIME_PROBE / 'observation.json'),
    'runtime_observation_sha256': q.digest(RUNTIME_PROBE / 'observation.json'),
    'runtime': probe,
    'runtime_version_probe': q.decode((RUNTIME_PROBE / '00.stdout').read_bytes()),
    'checker_sha256': checker_hash,
    'checker_modified': False,
    'build_inputs': build_pins,
    'wheelhouse_inputs': wheelhouse_pins,
    'command': list(map(str, command)),
    'portable_command': ['<cpython-3.13.18>', '-B', '<pr155-checkout>/verification/application_successor/check_installed_package.py',
                         '--repo', '<pr155-checkout>', '--build', '<historical-paired-build>', '--output', '<new-output>'],
    'historical_3_13_5_observation_preserved': True,
    'historical_generalized_full_gate': 'NOT_EXECUTED',
    'receiving_lean': 'NOT_EXECUTED',
    'aggregate_provider_admission': False,
    'review_approval': False,
    'release_authorized': False,
}
def save():
    REPORT.write_text(json.dumps(report, indent=2) + '\n')
save()
print('Running actual unchanged historical checker with CPython 3.13.18', flush=True)
env = {k: v for k, v in q.safe_environment(WHEELHOUSE, ANCHOR).items() if not k.startswith('GITHUB_')}
try:
    q.run_bounded(command, cwd=ANCHOR, env=env, timeout=7200, log=LOG)
except Exception as exc:
    report.update(status='FAIL', error=f'{type(exc).__name__}: {exc}')
else:
    report['status'] = 'PASS'
report['finished_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
report['log'] = {'path': LOG.name, 'sha256': q.digest(LOG)} if LOG.is_file() else None
report['raw_outputs'] = {}
for name in ['qualification.json', 'results.json', 'evidence_records.json']:
    p = OUT / name
    if p.is_file():
        report['raw_outputs'][name] = {'sha256': q.digest(p), 'report': q.decode(p.read_bytes())}
report['source_after'] = q.source_identity(ANCHOR, q.ANCHOR, q.ANCHOR_TREE, historical=True)
report['checker_unchanged'] = q.digest(CHECKER) == checker_hash
report['runtime_unchanged'] = all(q.digest(RUNTIME_ROOT / p) == pin['sha256'] for p, pin in runtime_files.items())
report['build_inputs_unchanged'] = build_pins == {str(p.relative_to(BUILD)): q.digest(p)
                                                for p in sorted(BUILD.rglob('*')) if p.is_file()}
report['wheelhouse_inputs_unchanged'] = wheelhouse_pins == {p.name: q.digest(p) for p in sorted(WHEELHOUSE.iterdir()) if p.is_file()}
if not all(report[k] for k in ['checker_unchanged', 'runtime_unchanged', 'build_inputs_unchanged', 'wheelhouse_inputs_unchanged']):
    report['status'] = 'FAIL'
    report['identity_failure'] = 'Observed source/runtime/input identities changed during execution'
save()
results = report['raw_outputs'].get('results.json', {}).get('report', {})
counts = {}
for status in results.get('suite', {}).get('outcomes', {}).values():
    counts[status] = counts.get(status, 0) + 1
print(json.dumps({'status': report['status'], 'output': str(OUT), 'report': str(REPORT),
                  'checks': results.get('checks'), 'actual_methods': counts,
                  'runtime_unchanged': report['runtime_unchanged']}, indent=2), flush=True)
