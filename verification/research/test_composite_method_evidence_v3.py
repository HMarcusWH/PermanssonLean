"""Synthetic unit controls; not a genuine GitHub or Lean qualification."""
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock

MODULE = Path(__file__).resolve().with_name('unified_composite_method_evidence_v3.py')
spec = importlib.util.spec_from_file_location('composite_candidate', MODULE)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
HOSTED = tuple(m.HOSTED)
RESEARCH = ['test_local.Example.test_ordinary', *HOSTED, 'test_local.Example.test_docstring']
APPLICATION = ['test_app.Example.test_value']
EXPECTED = {'research': RESEARCH, 'application': APPLICATION}
CONTEXT = {'repository': m.REPOSITORY, 'head_sha': 'a'*40, 'base_sha': 'b'*40,
           'checked_sha': 'c'*40, 'checked_tree': 'd'*40, 'event': 'pull_request',
           'run_id': 9, 'run_attempt': 1, 'pr_number': 163, 'event_sha256': 'e'*64,
           'accepted_release': 'f'*40, 'scope': 'canonical_commit_objects'}


def encoded(x):
    return json.dumps(x, sort_keys=True).encode()


def local_fixture():
    return {area: {'format': m.METHOD_FORMAT, 'discovered': list(methods), 'errors': [],
                   'outcomes': {name: 'SKIPPED' if name in HOSTED else 'PASS' for name in methods}}
            for area, methods in EXPECTED.items()}


def label(name):
    return f'{name.rsplit(".", 1)[-1]} ({name})'


def receipt(prefix):
    result = {'context': deepcopy(CONTEXT), 'independent_acceptance': False}
    if prefix == 'PROVIDER_ASSURANCE_QUALIFICATION':
        result.update(unselected=[], release_authority=False,
                      foreign_native_execution='REQUIRES_SEPARATE_PROVIDER_REPLAY')
    return result


def log_lines():
    # Match the actual hosted layout: nested unittest output, docstring
    # description on next line, optional BOM at concatenated log boundaries.
    a, b = HOSTED
    return [m.STEP, '##[endgroup]', label(RESEARCH[0]) + ' ... ok',
            label(a) + ' ... ' + label(RESEARCH[0]) + ' ... ok',
            'Ran 1 test in 0.001s', 'OK', 'ok', m.HOSTED[a] + ' ' + json.dumps(receipt(m.HOSTED[a])),
            label(b) + ' ... warning: sample', label(RESEARCH[0]) + ' ... ok',
            'Ran 1 test in 0.001s', 'OK', 'ok', m.HOSTED[b] + ' ' + json.dumps(receipt(m.HOSTED[b])),
            label(RESEARCH[-1]), 'A descriptive docstring ... ok', '', '--------',
            f'Ran {len(RESEARCH)} tests in 0.123s', '', 'OK', '##[group]Run later']


def raw_log(lines):
    return ''.join(('\ufeff' if i in (0, 3) else '') + '2026-12-13T18:21:41.1234567Z ' + line + '\n'
                   for i, line in enumerate(lines)).encode()


def selected_fixture():
    return {'format': m.SELECTION_FORMAT, 'repository': m.REPOSITORY, 'pull_request': 163,
            'head': 'a'*40, 'tree': 'd'*40, 'base': 'b'*40, 'synthetic': 'c'*40,
            'run': {'run_id': 9, 'run_attempt': 1, 'check_run_id': 23}, 'qualification_sha256': '1'*64}


class Partition(unittest.TestCase):
    def test_exact_origins(self):
        result = m.method_partition(EXPECTED, local_fixture())
        self.assertEqual(sum(r['local_outcome']=='SKIPPED' for r in result['research'].values()), 2)
        self.assertEqual(result['research'][HOSTED[0]]['required_origin'], 'HOSTED_RESEARCH_JOB')
        self.assertEqual(result['application'][APPLICATION[0]]['required_origin'], 'LOCAL_REPLAY')
        self.assertFalse(any(m.DENIALS.values()))

    def test_all_other_outcomes_rejected(self):
        for area, names in EXPECTED.items():
            for method in names:
                for bad in ('PASS', 'SKIPPED', 'FAIL', 'ERROR', 'EXPECTED_FAILURE', 'UNEXPECTED_SUCCESS', True, None):
                    records = local_fixture()
                    if records[area]['outcomes'][method] == bad:
                        continue
                    records[area]['outcomes'][method] = bad
                    with self.subTest(area=area, method=method, bad=bad), self.assertRaises(ValueError):
                        m.method_partition(EXPECTED, records)

    def test_missing_and_substituted_identity(self):
        for area in EXPECTED:
            records = local_fixture(); name = EXPECTED[area][0]
            records[area]['discovered'][0] = 'test_forged.Example.test_other'
            records[area]['outcomes']['test_forged.Example.test_other'] = records[area]['outcomes'].pop(name)
            with self.assertRaises(ValueError): m.method_partition(EXPECTED, records)
            records = local_fixture(); records[area]['outcomes'].pop(name)
            with self.assertRaises(ValueError): m.method_partition(EXPECTED, records)

    def test_duplicate_inventory(self):
        records = local_fixture(); records['research']['discovered'].append(RESEARCH[0])
        with self.assertRaises(ValueError): m.method_partition(EXPECTED, records)

    def test_missing_hosted_requirement(self):
        expected = deepcopy(EXPECTED); expected['research'].remove(HOSTED[1])
        records = local_fixture(); records['research']['discovered'].remove(HOSTED[1]); del records['research']['outcomes'][HOSTED[1]]
        with self.assertRaises(ValueError): m.method_partition(expected, records)

    def test_error_list_and_invalid_fields(self):
        records = local_fixture(); records['research']['errors'] = ['unrelated failure']
        with self.assertRaises(ValueError): m.method_partition(EXPECTED, records)
        records = local_fixture(); records['research']['complete'] = True
        with self.assertRaises(ValueError): m.method_partition(EXPECTED, records)

    def test_no_application_area(self):
        records = local_fixture(); del records['application']
        with self.assertRaises(ValueError): m.method_partition(EXPECTED, records)


class HostedLog(unittest.TestCase):
    def test_real_layout_docstrings_nested_suites_bom(self):
        found = m.parse_hosted_log(raw_log(log_lines()), RESEARCH, CONTEXT)
        self.assertEqual(set(found), set(HOSTED))

    def test_missing_or_duplicate_step(self):
        for lines in (log_lines()[1:], [m.STEP, *log_lines()]):
            with self.assertRaises(ValueError): m.parse_hosted_log(raw_log(lines), RESEARCH, CONTEXT)

    def test_failed_or_missing_complete_footer(self):
        lines = log_lines()
        for replacement in ('FAILED (failures=1)', 'OK (skipped=1)', 'OK (expected failures=1)'):
            changed = lines[:]; changed[-2] = replacement
            with self.assertRaises(ValueError): m.parse_hosted_log(raw_log(changed), RESEARCH, CONTEXT)
        with self.assertRaises(ValueError): m.parse_hosted_log(raw_log(lines[:-5]), RESEARCH, CONTEXT)

    def test_nested_footer_cannot_replace_outer(self):
        lines = log_lines(); lines[-4] = 'Ran 1 test in 0.123s'
        with self.assertRaises(ValueError): m.parse_hosted_log(raw_log(lines), RESEARCH, CONTEXT)

    def test_missing_literal_method(self):
        lines = [line for line in log_lines() if line != label(RESEARCH[-1])]
        with self.assertRaises(ValueError): m.parse_hosted_log(raw_log(lines), RESEARCH, CONTEXT)

    def test_duplicate_and_missing_receipt(self):
        for prefix in m.HOSTED.values():
            lines = log_lines(); i = next(i for i, line in enumerate(lines) if line.startswith(prefix+' '))
            with self.assertRaises(ValueError): m.parse_hosted_log(raw_log(lines[:i]+lines[i+1:]), RESEARCH, CONTEXT)
            with self.assertRaises(ValueError): m.parse_hosted_log(raw_log(lines[:i]+[lines[i]]+lines[i:]), RESEARCH, CONTEXT)

    def test_bad_receipt_context(self):
        for field in ('head_sha','checked_tree','run_id','run_attempt','event','pr_number','repository'):
            lines = log_lines(); i = next(i for i, line in enumerate(lines) if line.startswith(m.HOSTED[HOSTED[0]]+' '))
            report = receipt(m.HOSTED[HOSTED[0]]); report['context'][field] = 'foreign'
            lines[i] = m.HOSTED[HOSTED[0]]+' '+json.dumps(report)
            with self.subTest(field=field), self.assertRaises(ValueError): m.parse_hosted_log(raw_log(lines), RESEARCH, CONTEXT)

    def test_scope_and_authority_not_promoted(self):
        prefix = m.HOSTED[HOSTED[0]]
        for field, value in [('unselected',['unrun']),('independent_acceptance',True),('release_authority',True),('foreign_native_execution','PASS')]:
            lines = log_lines(); i = next(i for i, line in enumerate(lines) if line.startswith(prefix+' '))
            report = receipt(prefix); report[field] = value; lines[i] = prefix+' '+json.dumps(report)
            with self.assertRaises(ValueError): m.parse_hosted_log(raw_log(lines), RESEARCH, CONTEXT)

    def test_receipt_not_completed(self):
        lines = log_lines(); lines[6] = 'FAIL'
        with self.assertRaises(ValueError): m.parse_hosted_log(raw_log(lines), RESEARCH, CONTEXT)

    def test_receipt_outside_step(self):
        lines = log_lines(); line = lines.pop(7); lines.append(line)
        with self.assertRaises(ValueError): m.parse_hosted_log(raw_log(lines), RESEARCH, CONTEXT)

    def test_invalid_framing(self):
        with self.assertRaises(ValueError): m.parse_hosted_log(b'fake log\n'+raw_log(log_lines()), RESEARCH, CONTEXT)

    def test_duplicate_json_keys(self):
        with self.assertRaises(ValueError): m.read_json(b'{"a":1,"a":2}')
        with self.assertRaises(ValueError): m.read_json(b'{"a":NaN}')


class ReceiverPins(unittest.TestCase):
    def test_selection_pins(self):
        raw = encoded(selected_fixture())
        self.assertEqual(m.selection(raw,m.digest(raw)),selected_fixture())
        with self.assertRaises(ValueError): m.selection(raw,'0'*64)

    def test_invalid_identity(self):
        for key,bad in [('head','a'*7),('tree','Z'*40),('pull_request',True),('repository','another/repo')]:
            value = selected_fixture(); value[key] = bad; raw = encoded(value)
            with self.assertRaises(ValueError): m.selection(raw,m.digest(raw))
        value=selected_fixture(); value['run']['run_attempt']=0; raw=encoded(value)
        with self.assertRaises(ValueError): m.selection(raw,m.digest(raw))

    def test_local_bytes_and_link_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'source.json'; path.write_bytes(b'{}')
            self.assertEqual(m._read(path,20,m.digest(b'{}')),b'{}')
            with self.assertRaises(ValueError): m._read(path,20,'0'*64)
            with self.assertRaises(ValueError): m._read(path,1)
            linked=Path(tmp)/'link'; linked.symlink_to(path)
            with self.assertRaises(ValueError): m._read(linked,20)

    def test_pr_context_checks_actual_topology(self):
        s=selected_fixture(); ctx={'format':'Permansson.Hardening.CIContext.v1',**CONTEXT}
        p={'number':163,'state':'open','merged':False,'base':{'ref':'main','repo':{'full_name':m.REPOSITORY},'sha':s['base']},
           'head':{'repo':{'full_name':m.REPOSITORY},'sha':s['head']},'merge_commit_sha':s['synthetic']}
        objects={'/pulls/163':p,'/git/commits/'+s['head']:{'sha':s['head'],'tree':{'sha':s['tree']}},
                 '/git/commits/'+s['synthetic']:{'sha':s['synthetic'],'tree':{'sha':s['tree']},'parents':[{'sha':s['base']},{'sha':s['head']}]}}
        api=Mock(); api.json.side_effect=lambda path: objects[path]
        intake=Mock(); intake._run_context.return_value={'context':ctx,'job_id':77}
        self.assertEqual(m.verify_pr_context(api,s,intake)['job_id'],77)
        p['merged']=True
        with self.assertRaises(ValueError): m.verify_pr_context(api,s,intake)
        p['merged']=False; ctx['checked_tree']='e'*40
        with self.assertRaises(ValueError): m.verify_pr_context(api,s,intake)
        ctx['checked_tree']=s['tree']; objects['/git/commits/'+s['synthetic']]['parents'].reverse()
        with self.assertRaises(ValueError): m.verify_pr_context(api,s,intake)

    def test_bound_local_report_rejects_failure_stale_hash_and_forged_completion(self):
        # Synthetic receiver bytes and fake q adapter only. Does not perform a
        # real compiler run or supply a repository qualification receipt.
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp); (root/'freeze').mkdir(); (root/'run').mkdir()
            s=selected_fixture(); source={'commit':s['head'],'tree':s['tree']}
            q=SimpleNamespace(ROOT=root, REPORT='report', AUTHORITY={'release_authorized':False},
                              TARGETS=('PermanssonLean','PermanssonResearch'), EXTERNAL_GATES=('external',),
                              clean_source=lambda *args:source, verify_freeze=lambda data, **kw:data,
                              source_inventory=lambda *args:{'source.py':'a'*64})
            policy=encoded({'test_methods':EXPECTED})
            freeze=encoded({'source':source,'scope_sha256':m.digest(policy),'test_methods':EXPECTED,
                            'sources':{'source.py':'a'*64}})
            (root/'freeze/freeze.json').write_bytes(freeze)
            run={'format':q.REPORT,'source':source,'phase':'all','authority':q.AUTHORITY,
                 'local_complete':False,'release_complete':False,'freeze_sha256':m.digest(freeze),
                 'status':'LOCAL_OBSERVATIONS_EXTERNAL_GATES_OUTSTANDING',
                 'external_gates':{'external':{'status':'REQUIRES_SEPARATE_SOURCE_BOUND_EXECUTION'}},
                 'observations':{x:{'status':'PASS'} for x in (*q.TARGETS,'kernel_types')}}
            records=local_fixture()
            for area in EXPECTED:
                raw=encoded(records[area]); log=b'synthetic log'
                (root/f'run/{area}.execution.json').write_bytes(raw); (root/f'run/{area}.log').write_bytes(log)
                run['observations'][area]={'status':'FAILED_OR_BLOCKED' if area=='research' else 'PASS',
                                          'exit_code':1 if area=='research' else 0,'record_sha256':m.digest(raw),
                                          'log_sha256':m.digest(log),'method_count':len(EXPECTED[area])}
            def write_run():
                raw=encoded(run); (root/'run/qualification.json').write_bytes(raw); s['qualification_sha256']=m.digest(raw)
            write_run(); partition, pins, _=m.local_records(root,s,policy,q)
            self.assertEqual(partition['research'][HOSTED[0]]['local_outcome'],'SKIPPED')
            self.assertEqual(pins['freeze_sha256'],m.digest(freeze))
            (root/'run/research.log').write_bytes(b'changed')
            with self.assertRaises(ValueError): m.local_records(root,s,policy,q)
            (root/'run/research.log').write_bytes(b'synthetic log')
            run['local_complete']=True; write_run()
            with self.assertRaises(ValueError): m.local_records(root,s,policy,q)
            run['local_complete']=False; run['observations']['research']['exit_code']=0; write_run()
            with self.assertRaises(ValueError): m.local_records(root,s,policy,q)


class EvidenceRetention(unittest.TestCase):
    def test_retains_exact_log_receipts_and_writes_report_last(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / 'observation'
            raw = raw_log(log_lines())
            reports = m.parse_hosted_log(raw, RESEARCH, CONTEXT)
            result = {'hosted_log_sha256': m.digest(raw), 'method_evidence': {'research': {
                method: {'hosted_report_sha256': m.digest(encoded(reports[method]))} for method in HOSTED
            }}, **m.DENIALS}
            bad = deepcopy(result); bad['release_authorized'] = True
            with self.assertRaises(ValueError): m.write_observation(out,bad,raw,reports,encoded)
            self.assertFalse(out.exists())
            with self.assertRaises(ValueError): m.write_observation(out,result,raw+b'changed',reports,encoded)
            self.assertFalse(out.exists())
            m.write_observation(out,result,raw,reports,encoded)
            self.assertEqual((out/'hosted-research.log').read_bytes(),raw)
            for method,prefix in m.HOSTED.items():
                self.assertEqual((out/(prefix.lower()+'.json')).read_bytes(),encoded(reports[method]))
            self.assertEqual(m.read_json((out/'observation.json').read_bytes()),result)
            with self.assertRaises(FileExistsError): m.write_observation(out,result,raw,reports,encoded)


if __name__=='__main__': unittest.main(verbosity=2)
