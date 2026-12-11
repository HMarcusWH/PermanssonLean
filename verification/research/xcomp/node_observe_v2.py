"""Observe fixed Node planner/verifier and independent numeric cases at the exact E2 pin.

Operator-only local execution. Rust, receiving Lean, aggregate containment and
complete XCOMP admission are deliberately separate unexecuted obligations.
Provider source is materialized in a fresh external evidence directory; it is
never vendored into the receiving package by this observer.
"""
import argparse, hashlib, json, os, subprocess, sys, time
from pathlib import Path
R = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(R), str(R / 'apps/permansson/application-successor/src')]
from research.post_v201.compatibility.encabulator_native import _snapshot
from research.post_v201.compatibility.wire import ENCABULATOR, native_bytes, load
from research.post_v201.compatibility.encabulator_qualification import interval
from permansson_app.federation import encabulator_candidate_v2 as check
from permansson_app.identity import canonical_bytes

def require(condition, message):
    if not condition:
        raise ValueError(message)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--provider-root', required=True, type=Path)
    parser.add_argument('--node', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    PIN = '488b503371d1d573824d6c4b9493afd468dec7fa'
    NODE = args.node.resolve(strict=True)
    h = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
    observer_sha256 = h(Path(__file__))
    receiver_files = {str(Path(m.__file__).resolve().relative_to(R)): h(m.__file__) for name, m in list(sys.modules.items()) if (name.startswith('permansson_app') or name.startswith('research.post_v201.compatibility')) and getattr(m, '__file__', None) and (Path(m.__file__).suffix == '.py') and Path(m.__file__).resolve().is_relative_to(R)}
    receiver_files['research/post_v201/compatibility/native/certify.mjs'] = h(R / 'research/post_v201/compatibility/native/certify.mjs')
    ref = next((r for r in json.loads((R / 'research/post_v201/compatibility/provider_replay_reference.v1.json').read_bytes())['records'] if r['operation'] == 'encabulator-native'))['provenance']
    require(h(sys.executable) == ref['python_sha256'], 'Python executable differs from historical pin')
    require(h(NODE) == ref['node_sha256'], 'pinned native observation requirement failed')
    require(subprocess.check_output([NODE, '--version']).decode().strip() == ref['node'], 'pinned native observation requirement failed')
    out = args.output.absolute()
    require(not out.exists() and (not out.resolve().is_relative_to(R)), 'new external evidence directory required')
    out.mkdir(parents=True)
    src = out / 'source'
    tree = _snapshot(args.provider_root.resolve(strict=True), PIN, src)
    require(tree == ref['v2']['tree'], 'pinned native observation requirement failed')
    initial_files = {p.relative_to(src).as_posix(): h(p) for p in src.rglob('*') if p.is_file()}
    rt = src / 'companions/proof-runtime'
    env = {'PATH': os.defpath, 'LANG': 'C.UTF-8', 'PYTHONDONTWRITEBYTECODE': '1'}
    enc = lambda x: native_bytes(ENCABULATOR, x)
    commands = []
    results = []

    def portable(arg):
        text = str(arg)
        for path, label in ((str(NODE), '<NODE>'), (str(Path(sys.executable)), '<PYTHON>'), (str(src), '<PROVIDER>'), (str(out), '<EVIDENCE>'), (str(R), '<RECEIVER>')):
            if text == path or text.startswith(path + '/'):
                return label + text[len(path):]
        return text

    def run(args, label, success=True):
        start = time.monotonic()
        p = subprocess.run([str(x) for x in args], cwd=src, env=env, capture_output=True, timeout=30)
        (out / (label + '.stdout')).write_bytes(p.stdout)
        (out / (label + '.stderr')).write_bytes(p.stderr)
        commands.append({'label': label, 'argv': [str(x) for x in args], 'portable_argv': [portable(x) for x in args], 'exit_code': p.returncode, 'stdout_sha256': hashlib.sha256(p.stdout).hexdigest(), 'stderr_sha256': hashlib.sha256(p.stderr).hexdigest(), 'seconds': time.monotonic() - start})
        if success:
            require(p.returncode == 0, (label, p.stderr.decode(errors='replace')))
        else:
            require(p.returncode != 0, label + ' should fail')
        return p.stdout

    def verify(proof, goal, label):
        pp = out / (label + '.proof.json')
        gp = out / (label + '.goal.json')
        pp.write_bytes(proof)
        gp.write_bytes(enc(goal))
        native = run([NODE, rt / 'cli.mjs', 'verify', pp, gp], label + '.node_verify')
        require(load(native) == goal, (label, 'native goal differs'))
        reference = run([sys.executable, '-I', '-B', src / 'verification/check_proof_v1.py', pp, gp], label + '.reference')
        require(load(reference) == goal, (label, 'independent goal differs'))
        return {'proof_sha256': h(pp), 'goal_sha256': h(gp), 'node_verifier_result_sha256': hashlib.sha256(native).hexdigest(), 'reference_result_sha256': hashlib.sha256(reference).hexdigest()}
    for sense in ('maximize', 'minimize'):
        original = interval(sense)
        mapped = check.standard_form(original)
        inp = out / (sense + '.input.json')
        inp.write_bytes(enc(mapped['problem']))
        proof = run([NODE, rt / 'cli.mjs', 'plan', 'linear-program', inp], sense + '.plan')
        data = load(proof)
        require([s['rule'] for s in data['steps']] == ['linearProgramProblem', 'linearProgramCertificate'], 'pinned native observation requirement failed')
        witness = data['steps'][1]['witness']
        reflected = check.reflect_lp(original, mapped, witness)
        checked = verify(proof, reflected['goal'], sense)
        results.append({'id': sense, 'status': 'NATIVE_NODE_AND_REFERENCE_VERIFIED', 'original_objective': reflected['legacy_receipt']['objective_value'], **checked})
    cases = [('infeasible', interval(lower='0', upper=None, rows=[{'id': 'impossible', 'coefficients': {'x': '1'}, 'relation': '<=', 'rhs': '-1'}]), {'kind': 'infeasible', 'dual': ['1']}), ('unbounded', interval(lower='0', upper=None, rows=[{'id': 'lower', 'coefficients': {'x': '-1'}, 'relation': '<=', 'rhs': '0'}]), {'kind': 'unbounded', 'primal': ['0', '0'], 'ray': ['1', '1']})]
    for label, original, witness in cases:
        mapped = check.standard_form(original)
        inp = out / (label + '.input.json')
        inp.write_bytes(enc({'problem': mapped['problem'], 'witness': witness}))
        proof = run([NODE, R / 'research/post_v201/compatibility/native/certify.mjs', rt, inp], label + '.certify')
        reflected = check.reflect_lp(original, mapped, witness)
        checked = verify(proof, reflected['goal'], label)
        results.append({'id': label, 'status': 'NATIVE_NODE_AND_REFERENCE_VERIFIED', 'legacy_receipt_present': reflected['legacy_receipt'] is not None, **checked})
    request = {'format': check.REQUEST, 'operation': 'signed_gram', 'labels': ['a', 'b', 'c'], 'left': ['1', '0', '99'], 'right': ['1', '1', '-99'], 'coefficient': '2', 'mask': [True, True, False], 'norm': 'euclidean_squared'}
    mapped = check.prepare_request(request)
    inp = out / 'gram.input.json'
    inp.write_bytes(enc(mapped['native_request']))
    proof = run([NODE, rt / 'cli.mjs', 'plan', 'signed-gram', inp], 'gram.plan')
    checked = verify(proof, mapped['goal'], 'gram')
    receiver = check.check_candidate(request, {k: mapped[k] for k in ('goal', 'selected_labels', 'mask', 'norm')})
    require(receiver['result']['original_witness'] == ['0', '1', '0'], 'pinned native observation requirement failed')
    results.append({'id': 'signed_gram_masked', 'status': 'NATIVE_NODE_AND_REFERENCE_VERIFIED', 'original_witness': receiver['result']['original_witness'], 'original_quadratic_value': receiver['result']['original_quadratic_value'], **checked})
    large = {'objective': ['0'] * 26, 'constraints': [['1' if j == 6 + i else '0' for j in range(26)] for i in range(20)], 'rhs': ['0'] * 20}
    p = out / 'overcap.input.json'
    p.write_bytes(enc(large))
    run([NODE, rt / 'cli.mjs', 'plan', 'linear-program', p], 'expanded_26_cap_24', False)
    bad = {**mapped['goal'], 'quadraticValue': '0'}
    p = out / 'gram.wrong_goal.json'
    p.write_bytes(enc(bad))
    run([NODE, rt / 'cli.mjs', 'verify', out / 'gram.proof.json', p], 'wrong_goal', False)
    require(h(NODE) == ref['node_sha256'], 'pinned native observation requirement failed')
    files = {p.relative_to(src).as_posix(): h(p) for p in src.rglob('*') if p.is_file()}
    require(files == initial_files, 'provider source changed during execution')
    require(h(Path(__file__)) == observer_sha256, 'observer source changed during execution')
    require(all((h(R / p) == pin for p, pin in receiver_files.items())), 'receiver numeric checker source changed during execution')
    report = {'format': 'Permansson.XComp.PinnedNodeObservation.v2', 'observer': {'path': 'verification/research/xcomp/node_observe_v2.py', 'sha256': observer_sha256}, 'receiver_working_files': receiver_files, 'python': {'path': sys.executable, 'version': sys.version, 'sha256': h(sys.executable)}, 'scope': 'NODE_PLANNER_NODE_VERIFIER_PYTHON_REFERENCE_AND_RECEIVER_NUMERIC_ONLY', 'provider': {'repository': 'HMarcusWH/Riemann-Encabulator-2', 'commit': PIN, 'tree': tree}, 'node': {'path': str(NODE), 'version': ref['node'], 'sha256': h(NODE)}, 'source_inventory_sha256': hashlib.sha256(canonical_bytes(files)).hexdigest(), 'receiver_head': subprocess.check_output(['git', '-C', str(R), 'rev-parse', 'HEAD']).decode().strip(), 'receiver_clean': not subprocess.check_output(['git', '-C', str(R), 'status', '--porcelain']).strip(), 'results': results, 'commands': commands, 'native_node_execution_observed': True, 'native_node_verifier_observed': True, 'native_rust_verifier_observed': False, 'native_matrix_or_exp_observed': False, 'receiving_lean_executed': False, 'aggregate_enforcement_qualified': False, 'request_runtime_admitted': False, 'full_xcomp_tuple_qualified': False, 'release_authorized': False, 'blockers': ['Rust1.85.1 unavailable; selected Rust numeric/verifier worlds not executed', 'Receiver source qualification is separate from this provider observation', 'No aggregate request-runtime backend admitted', 'Historical signed-Gram Lean replay is a distinct obligation']}
    (out / 'source_inventory.json').write_text(json.dumps(files, sort_keys=True) + '\n')
    (out / 'observation.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'report': str(out / 'observation.json'), 'positive_cases': len(results), 'observed_commands': len(commands), 'native_node_execution_observed': True, 'full_xcomp_tuple_qualified': False}))
    return 0
if __name__ == '__main__':
    raise SystemExit(main())
