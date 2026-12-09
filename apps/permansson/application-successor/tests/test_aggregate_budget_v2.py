"""Synthetic cumulative-accounting and staging controls, not cgroup qualification."""
from dataclasses import replace
from pathlib import Path
import json
import sys
import tempfile
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"src"))
from permansson_app.errors import AppError
from permansson_app.federation.aggregate_budget_v2 import AggregateLimits, AggregateLedger, KernelSample, STAGES
from permansson_app.federation.worker_supervisor_v2 import StagedObservation, reject_external_execution
from permansson_app.federation.platform_contract_v2 import check_leaf_limits, parse_sample, cgroup_mount, probe


def sample(n=0,cpu=0,peak=0,tasks=0,current=0,populated=False,**changes):
    return replace(KernelSample("fresh-group",n,cpu,peak,tasks,current,populated,0,0,0,0),**changes)


def limits(**changes):
    return replace(AggregateLimits(wall_ns=1000,cpu_us=100,memory_bytes=1000,tasks=4,
                                   output_bytes=4096,stream_bytes=32,work_units=100),**changes)


def complete(ledger, *, cpu_per_stage=10, start=0, end=5):
    for i,name in enumerate(STAGES[start:end],start+1):
        ledger.begin(name)
        ledger.charge(emitted_bytes=1,stream_bytes=1,work_units=1)
        ledger.end(name,sample(i,i*cpu_per_stage,50,2),exit_code=0)


class AggregateBudgetTests(unittest.TestCase):
    def test_exact_complete_observation_never_admitted(self):
        l=AggregateLedger(limits(),sample());complete(l)
        result=l.finish(sample(6,50,50,2))
        self.assertEqual((result['cpu_us'],result['output_bytes'],result['work_units']),(50,10,5))
        self.assertEqual(result['status'],'OBSERVED_COUNTERS_WITHIN_LIMITS_NOT_ADMITTED')
        for k in ('strict_cumulative_cpu_enforced','kernel_containment_qualified','resource_admitted','permission_to_execute','release_authorized'):
            self.assertIs(result[k],False)

    def test_two_workers_jointly_exhaust_cpu(self):
        l=AggregateLedger(limits(),sample());l.begin('parse');l.end('parse',sample(1,60,10,1),exit_code=0)
        l.begin('produce')
        # Two stages/workers each consume 60, each below 100. Total 120 must fail.
        with self.assertRaisesRegex(AppError,'BUDGET_CPU'):l.end('produce',sample(2,120,10,1),exit_code=0)
        with self.assertRaises(AppError):l.begin('produce')

    def test_final_cpu_accounted_after_last_stage(self):
        l=AggregateLedger(limits(),sample());complete(l)
        with self.assertRaisesRegex(AppError,'BUDGET_CPU'):l.finish(sample(6,101,50,2))

    def test_counter_reset_group_reuse_and_nested_stages(self):
        for second in (sample(2,0,10,1),sample(2,60,9,1),sample(2,60,10,1,group='other'),sample(1,60,10,1)):
            l=AggregateLedger(limits(),sample());l.begin('parse');l.observe(sample(1,60,10,1))
            with self.assertRaises(AppError):l.observe(second)
        for initial in (sample(0,1),sample(0,tasks=1),sample(0,tasks=1,current=1,populated=True)):
            with self.assertRaises(AppError):AggregateLedger(limits(),initial)
        l=AggregateLedger(limits(),sample());l.begin('parse')
        with self.assertRaises(AppError):l.begin('produce')
        with self.assertRaises(AppError):l.end('parse',sample(1),exit_code=0)

    def test_out_of_order_missing_and_unbound_stage(self):
        l=AggregateLedger(limits(),sample())
        with self.assertRaises(AppError):l.end(None,sample(1),exit_code=0)
        l=AggregateLedger(limits(),sample())
        with self.assertRaises(AppError):l.begin('verify')
        l=AggregateLedger(limits(),sample());complete(l,end=4)
        with self.assertRaises(AppError):l.finish(sample(6,50,50,2))

    def test_live_descendant_rejects_success_and_cancel(self):
        l=AggregateLedger(limits(),sample());l.begin('parse')
        with self.assertRaisesRegex(AppError,'descendant'):l.end('parse',sample(1,10,10,2,1,True),exit_code=0)
        l=AggregateLedger(limits(),sample());l.begin('parse')
        with self.assertRaises(AppError):l.cancel()
        with self.assertRaises(AppError):l.finish(sample(1))
        l=AggregateLedger(limits(),sample());complete(l)
        with self.assertRaisesRegex(AppError,'descendant'):l.finish(sample(6,50,50,2,1,True))

    def test_task_memory_event_and_wall_limits(self):
        for s in (sample(1,tasks=5),sample(1,pids_max_events=1),sample(1,peak=1001),sample(1,oom_events=1),sample(1,oom_kills=1),sample(1,memory_max_events=1),sample(1001)):
            l=AggregateLedger(limits(),sample());l.begin('parse')
            with self.assertRaises(AppError):l.observe(s)

    def test_combined_output_and_work_no_reset(self):
        l=AggregateLedger(limits(output_bytes=64,stream_bytes=32),sample());l.begin('parse');l.charge(emitted_bytes=20,stream_bytes=10,work_units=60)
        l.end('parse',sample(1,1),exit_code=0);l.begin('produce')
        with self.assertRaisesRegex(AppError,'BUDGET_OUTPUT'):l.charge(emitted_bytes=30,stream_bytes=5)
        l=AggregateLedger(limits(),sample());l.begin('parse');l.charge(stream_bytes=17);l.end('parse',sample(1),exit_code=0);l.begin('produce')
        with self.assertRaisesRegex(AppError,'BUDGET_STREAM'):l.charge(stream_bytes=16)
        l=AggregateLedger(limits(),sample());l.begin('parse');l.charge(work_units=60);l.end('parse',sample(1),exit_code=0);l.begin('produce')
        with self.assertRaisesRegex(AppError,'BUDGET_WORK'):l.charge(work_units=41)

    def test_invalid_integer_alias_and_negative_charges(self):
        for changes in ({'tasks':True},{'cpu_us':0},{'wall_ns':-1},{'output_bytes':8},{'memory_bytes':2**40}):
            with self.assertRaises(AppError):AggregateLimits(**changes)
        for charge in ({'emitted_bytes':True},{'stream_bytes':-1},{'work_units':1.5}):
            l=AggregateLedger(limits(),sample());l.begin('parse')
            with self.assertRaises(AppError):l.charge(**charge)
        with self.assertRaises(AppError):sample(True)

    def test_provider_failure_never_value(self):
        l=AggregateLedger(limits(),sample());l.begin('parse')
        with self.assertRaisesRegex(AppError,'no mathematical result'):l.end('parse',sample(1,20,20,1),exit_code=2)
        with self.assertRaises(AppError):l.finish(sample(2,20,20,1))

    @unittest.skipUnless(sys.platform=='linux','Linux no-replace observation route only')
    def test_atomic_staged_observation_and_actual_byte_total(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)/'out'
            with StagedObservation(out,limits(),sample()) as s:
                for i,stage in enumerate(STAGES,1):
                    s.ledger.begin(stage);s.write(stage+'.txt',b'abc');s.ledger.end(stage,sample(i,i*10,50,2),exit_code=0)
                report=s.publish(sample(6,50,50,2))
                self.assertFalse(report['resource_admitted'])
                self.assertEqual(report['total_published_bytes'],sum(p.stat().st_size for p in out.iterdir()))
                self.assertEqual(json.loads((out/'observation.json').read_text()),report)
            self.assertTrue(out.is_dir())

    @unittest.skipUnless(sys.platform=='linux','Linux no-replace observation route only')
    def test_no_partial_output_and_no_overwrite(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)/'out'
            with self.assertRaises(AppError),StagedObservation(out,limits(),sample()) as s:
                s.ledger.begin('parse');s.write('stdout',b'a');s.ledger.end('parse',sample(1,1,1,1),exit_code=1)
            self.assertFalse(out.exists())
            with StagedObservation(out,limits(),sample()) as s:
                complete(s.ledger)
                out.mkdir();(out/'sentinel').write_text('keep')
                with self.assertRaises(OSError):s.publish(sample(6,50,50,2))
            self.assertEqual(list(out.iterdir()),[out/'sentinel'])

    def test_final_report_is_part_of_output_budget(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)/'out'
            with StagedObservation(out,limits(output_bytes=100,stream_bytes=32),sample()) as s:
                complete(s.ledger)
                with self.assertRaises(AppError):s.publish(sample(6,50,50,2))
            self.assertFalse(out.exists())

    def test_disabled_native_route(self):
        with self.assertRaises(AppError) as caught:reject_external_execution()
        self.assertEqual(caught.exception.code,'PLATFORM_UNQUALIFIED')

    def test_tampered_staged_evidence_not_published(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)/'out'
            with StagedObservation(out,limits(),sample()) as s:
                for i,stage in enumerate(STAGES,1):
                    s.ledger.begin(stage);s.write(stage+'.txt',b'abc');s.ledger.end(stage,sample(i,i*10,50,2),exit_code=0)
                (s._root/'parse.txt').write_bytes(b'def')
                with self.assertRaises(AppError):s.publish(sample(6,50,50,2))
            self.assertFalse(out.exists())
