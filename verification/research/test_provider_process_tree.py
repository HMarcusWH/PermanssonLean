"""I05 observer controls. The live shared-group probe is read-only and unqualified."""
from pathlib import Path
import sys
import unittest

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'apps/permansson/application-successor/src'))
from permansson_app.errors import AppError
from permansson_app.federation.aggregate_budget_v2 import AggregateLimits
from permansson_app.federation.platform_contract_v2 import (CgroupObserver, check_leaf_limits, parse_sample, probe, cgroup_mount)


def records():
    return {'cpu.stat':'usage_usec 25\nuser_usec 10\nsystem_usec 15\n',
            'memory.peak':'500\n','memory.events':'low 0\nhigh 0\nmax 0\noom 0\noom_kill 0\n',
            'pids.peak':'3\n','pids.events':'max 0\n','pids.current':'0\n','cgroup.events':'populated 0\nfrozen 0\n'}


class ProcessTreeObservationTests(unittest.TestCase):
    def test_actual_kernel_record_shape(self):
        row=parse_sample('group',100,records())
        self.assertEqual((row.cpu_us,row.peak_memory,row.peak_tasks,row.current_tasks,row.populated),(25,500,3,0,False))
        for field,value in (('cpu.stat','usage_usec 2\nusage_usec 3'),('memory.peak','max'),('pids.events','max -1'),('cgroup.events','populated 2'),('pids.current','4')):
            bad=records();bad[field]=value
            with self.assertRaises(AppError):parse_sample('group',100,bad)
        bad=records();bad.pop('cpu.stat')
        with self.assertRaises(AppError):parse_sample('group',100,bad)

    def test_cpu_rate_never_cumulative_claim(self):
        conf={'memory.max':'1000\n','memory.swap.max':'0\n','memory.oom.group':'1\n','pids.max':'4\n','cpu.max':'10000 100000\n'}
        r=check_leaf_limits(conf,AggregateLimits())
        self.assertIs(r['cpu_rate_is_cumulative_limit'],False);self.assertIs(r['resource_admitted'],False)
        for field,value in (('memory.max','max'),('pids.max','100'),('memory.swap.max','1'),('memory.oom.group','0'),('cpu.max','max 100000')):
            with self.assertRaises(AppError):check_leaf_limits({**conf,field:value},AggregateLimits())

    def test_mountinfo_read_only_and_non_cgroup(self):
        info='59 55 0:24 / /sys/fs/cgroup ro,nosuid,nodev - cgroup2 cgroup2 rw,nsdelegate\n'
        self.assertEqual(cgroup_mount('/sys/fs/cgroup/leaf',info),(Path('/sys/fs/cgroup'),True))
        with self.assertRaises(AppError):cgroup_mount('/tmp/fake',info)
        over=info+'60 59 0:25 / /sys/fs/cgroup/leaf rw - tmpfs tmpfs rw\n'
        with self.assertRaises(AppError):cgroup_mount('/sys/fs/cgroup/leaf',over)

    def test_shared_actual_platform_probe_is_never_admission(self):
        result=probe()
        self.assertFalse(result['resource_admitted']);self.assertFalse(result['kernel_containment_qualified'])
        self.assertEqual(result['native_execution'],'DISABLED_PENDING_REAL_QUALIFICATION')
        self.assertIn('cgroup_kill_and_quiescence',result['remaining_boundary_evidence'])
        if result['details'].get('path')==result['details'].get('mount') and result['details']:
            self.assertIn('SHARED_MOUNT_ROOT_NOT_DEDICATED',result['readiness_blockers'])

    def test_regular_directory_not_kernel_observer(self):
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(AppError):CgroupObserver(tmp)
