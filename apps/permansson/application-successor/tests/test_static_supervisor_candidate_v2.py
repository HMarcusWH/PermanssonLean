"""Candidate unit controls never count as cgroup qualification."""
from hashlib import sha256
from pathlib import Path
import struct
import os
import select
import signal
import subprocess
import tempfile
import sys
import unittest
from unittest.mock import patch

APP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(APP / 'src'))
from permansson_app.errors import AppError
from permansson_app.federation.aggregate_budget_v2 import AggregateLedger, AggregateLimits, KernelObservation
from permansson_app.federation.static_supervisor_candidate_v2 import (
    AUTHORITY, CLONE_FORBIDDEN, OutputBoundary, StaticSupervisorCandidate, seccomp_instructions, static_elf,
)
from permansson_app.federation.worker_supervisor_v2 import CgroupBudgetDomain, execute_registered_pipeline


def elf(*, tag=1, machine=62, kind=2, flags=5):
    ident = b'\x7fELF\x02\x01\x01' + b'\0' * 9
    header = struct.pack('<HHIQQQIHHHHHH', kind, machine, 1, 0x401000, 64, 0, 0, 64, 56, 1, 0, 0, 0)
    segment = struct.pack('<IIQQQQQQ', tag, flags, 0, 0x400000, 0, 120, 120, 4096)
    return ident + header + segment


def decision(number, *, arch=0xC000003E, flags=0, mmap_flags=0):
    """Independent tiny classic-BPF evaluator for the fixed policy's opcodes."""
    data = struct.pack('<IIQ6Q', number, arch, 0, flags, 0, 0, mmap_flags, 0, 0)
    rows = seccomp_instructions(); pc = accumulator = 0
    for _ in range(1000):
        code, jt, jf, value = rows[pc]
        if code == 0x20: accumulator = struct.unpack_from('<I', data, value)[0]; pc += 1
        elif code == 0x15: pc += 1 + (jt if accumulator == value else jf)
        elif code == 0x35: pc += 1 + (jt if accumulator >= value else jf)
        elif code == 0x45: pc += 1 + (jt if accumulator & value else jf)
        elif code == 0x06: return value
        else: raise AssertionError(code)
    raise AssertionError('filter did not terminate')


class StaticSupervisorCandidateTests(unittest.TestCase):
    def test_static_image_accepts_only_bounded_x86_64_et_exec(self):
        raw=elf(); self.assertEqual(static_elf(raw)['sha256'],sha256(raw).hexdigest())
        for bad in (b'',raw[:100],elf(machine=183),elf(kind=3),b'#! /bin/sh\n',raw.replace(b'\x7fELF',b'NOPE',1)):
            with self.subTest(length=len(bad)), self.assertRaises(AppError): static_elf(bad)

    def test_interpreter_dynamic_segments_and_executable_stack_are_rejected(self):
        for tag in (2,3,0x6474E551):
            with self.subTest(tag=tag),self.assertRaises(AppError): static_elf(elf(tag=tag))

    def test_real_dynamic_system_binary_is_not_a_supported_runtime(self):
        path=Path('/usr/bin/true')
        if path.is_file():
            raw=path.read_bytes()
            if raw[:4]==b'\x7fELF':
                header=struct.unpack_from('<HHIQQQIHHHHHH',raw,16)
                tags=[struct.unpack_from('<I',raw,header[4]+i*header[8])[0] for i in range(header[9])]
                if 2 in tags or 3 in tags:
                    with self.assertRaises(AppError):static_elf(raw)
                    return
        with self.assertRaises(AppError):static_elf(elf(tag=3))

    def test_seccomp_checks_abi_network_namespace_and_ptrace(self):
        self.assertEqual(decision(1),0x7fff0000)
        for number in (41,42,101,165,166,272,308,319,425):
            with self.subTest(number=number):self.assertEqual(decision(number)&0xffff0000,0x00050000)
        self.assertEqual(decision(1,arch=0x40000003),0x80000000)
        self.assertEqual(decision(0x40000001),0x80000000)

    def test_fork_clone_cannot_create_namespaces_or_trace(self):
        self.assertEqual(decision(56,flags=0x1200011),0x7fff0000)
        self.assertTrue(CLONE_FORBIDDEN & 0x2000)
        self.assertTrue(CLONE_FORBIDDEN & 0x8000)
        for bit in (1<<i for i in range(32) if CLONE_FORBIDDEN&(1<<i)):
            with self.subTest(flag=bit):self.assertNotEqual(decision(56,flags=bit|17),0x7fff0000)
        self.assertEqual(decision(435),0x00050000|38)

    def test_huge_pages_cannot_bypass_memory_accounting(self):
        self.assertEqual(decision(9,mmap_flags=0x22),0x7fff0000)
        self.assertNotEqual(decision(9,mmap_flags=0x40022),0x7fff0000)

    def test_failed_attempt_streams_share_one_ledger(self):
        ledger=AggregateLedger(AggregateLimits(output_bytes=10),KernelObservation('a'*32,(1,1),1,0,0,0,False))
        first=OutputBoundary(ledger);ledger.begin_attempt('producer')
        first.accept('stdout',b'abcd'); first.accept('stderr',b'ef')
        self.assertFalse(ledger.finish_attempt(exit_code=1,independent_check_passed=False))
        second=OutputBoundary(ledger); ledger.begin_attempt('producer')
        with self.assertRaises(AppError):second.accept('artifact',b'12345')
        self.assertEqual(ledger.snapshot()['output_bytes'],11)
        self.assertEqual(second.result()['artifact'],b'')
        self.assertEqual(first.result()['stdout'],b'abcd')

    def test_invalid_stream_never_changes_accounting(self):
        ledger=AggregateLedger(AggregateLimits(),KernelObservation('b'*32,(1,1),1,0,0,0,False))
        with self.assertRaises(AppError):OutputBoundary(ledger).accept('arbitrary_path',b'x')
        self.assertEqual(ledger.snapshot()['output_bytes'],0)

    def test_actual_unprivileged_or_unsealed_host_refuses_before_fork(self):
        with patch('os.fork',side_effect=AssertionError('no worker may start')):
            with self.assertRaises(AppError):
                StaticSupervisorCandidate(Path('/tmp'),Path('/tmp'),worker_uid=65536,worker_gid=65536)

    def test_two_runtime_parents_cannot_lock_the_same_worker_identity(self):
        from permansson_app.federation.static_supervisor_candidate_v2 import UID_LOCK_ROOT, lock_worker_identity
        real_fstat=os.fstat;seen=[]
        with tempfile.TemporaryDirectory() as tmp:
            def opened(path):
                seen.append(path)
                return os.open(tmp,os.O_RDONLY|os.O_DIRECTORY)
            def ownership_fixture(fd):
                # A unit-only ownership shim; flock itself is a real OS operation.
                value=list(real_fstat(fd));value[4]=0
                return os.stat_result(value)
            with patch.object(CgroupBudgetDomain,'_open_sealed_directory',side_effect=opened), patch('os.fstat',side_effect=ownership_fixture):
                first=lock_worker_identity(65536)
                try:
                    with self.assertRaises(BlockingIOError):lock_worker_identity(65536)
                finally:os.close(first)
            self.assertEqual(seen,[UID_LOCK_ROOT,UID_LOCK_ROOT])

    def test_kill_poll_reaps_only_selected_child_before_zero_pid_completion(self):
        if sys.platform!='linux':
            with self.assertRaises(AppError):static_elf(elf(machine=183))
            return
        worker=subprocess.Popen([sys.executable,'-I','-c','import time;time.sleep(30)'])
        unrelated=subprocess.Popen([sys.executable,'-I','-c','raise SystemExit(7)'])
        domain=CgroupBudgetDomain.__new__(CgroupBudgetDomain)
        state={'reaped':False}
        def reap():
            if not state['reaped']:
                pid,status=os.waitpid(worker.pid,os.WNOHANG)
                if pid:state['reaped']=True;worker.returncode=os.waitstatus_to_exitcode(status)
        domain.set_owned_child_reaper(reap)
        domain._write=lambda name,value:worker.kill()
        domain.observe=lambda:KernelObservation('c'*32,(1,1),1,0,0,0 if state['reaped'] else 1,False)
        domain.run_id='c'*32;domain._identity=(1,1)
        try:
            result=domain.kill_and_wait()
            self.assertEqual(result['status'],'KERNEL_DOMAIN_OBSERVED_EMPTY')
            self.assertEqual(worker.returncode,-signal.SIGKILL)
            self.assertEqual(unrelated.wait(timeout=5),7,'unrelated child status was stolen')
        finally:
            if worker.returncode is None:worker.kill();worker.wait(timeout=5)
            if unrelated.returncode is None:unrelated.kill();unrelated.wait(timeout=5)

    def test_candidate_cannot_change_production_admission_or_authority(self):
        self.assertTrue(AUTHORITY and all(value is False for value in AUTHORITY.values()))
        with patch('os.fork',side_effect=AssertionError('production remains disabled')):
            with self.assertRaises(AppError):execute_registered_pipeline('static.fixture.v2',b'{}')


    def _isolated(self, code):
        import permansson_app
        prefix=str(Path(permansson_app.__file__).resolve().parent.parent)
        return subprocess.run([sys.executable,'-I','-B','-c',"import sys;sys.path.insert(0,"+repr(prefix)+");"+code],capture_output=True,timeout=10)

    def test_real_kernel_filter_denies_network_and_input_descriptor_execution(self):
        if sys.platform!='linux':
            with self.assertRaises(AppError):static_elf(elf(machine=183))
            return
        code="""import os,fcntl,socket,errno
from pathlib import Path
from permansson_app.federation.static_supervisor_candidate_v2 import _prctl,_install_seccomp,F_ADD_SEALS
fd=os.memfd_create('unit-input',os.MFD_CLOEXEC|os.MFD_ALLOW_SEALING)
raw=Path(sys.executable).read_bytes();offset=0
while offset<len(raw):offset+=os.write(fd,raw[offset:])
os.fchmod(fd,0o400);fcntl.fcntl(fd,F_ADD_SEALS,15);os.dup2(fd,0);os.close(fd)
_prctl(38,1);_install_seccomp()
try:socket.socket(socket.AF_INET,socket.SOCK_STREAM)
except OSError as exc:assert exc.errno==errno.EPERM
else:os._exit(10)
try:os.execve(0,['forbidden-input'],{})
except OSError as exc:assert exc.errno==errno.EACCES
else:os._exit(11)
try:os.fchmod(0,0o700)
except OSError as exc:assert exc.errno==errno.EPERM
else:os._exit(12)
os.write(1,b'FILTER_AND_INPUT_DENIED\\n');os._exit(0)
"""
        result=self._isolated(code)
        self.assertEqual(result.returncode,0,result.stderr.decode())
        self.assertEqual(result.stdout,b'FILTER_AND_INPUT_DENIED\n')

    def test_parent_death_kills_stopped_pre_attachment_launcher(self):
        if sys.platform!='linux' or not hasattr(os,'pidfd_open'):
            with self.assertRaises(AppError):static_elf(elf(machine=183))
            return
        import permansson_app
        prefix=str(Path(permansson_app.__file__).resolve().parent.parent)
        code="""import os,signal,time,sys
from permansson_app.federation.static_supervisor_candidate_v2 import _arm_parent_death
parent=os.getpid();child=os.fork()
if child==0:
 _arm_parent_death(parent);print(os.getpid(),flush=True);os.kill(os.getpid(),signal.SIGSTOP);os._exit(13)
while True:time.sleep(1)
"""
        proc=subprocess.Popen([sys.executable,'-I','-B','-c',"import sys;sys.path.insert(0,"+repr(prefix)+");"+code],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        pidfd=None
        try:
            self.assertTrue(select.select([proc.stdout],[],[],5)[0],'launcher did not report readiness')
            child=int(proc.stdout.readline());pidfd=os.pidfd_open(child)
            proc.kill();proc.wait(timeout=5)
            self.assertTrue(select.select([pidfd],[],[],5)[0],'stopped launcher survived receiver death')
        finally:
            if proc.poll() is None:proc.kill()
            proc.communicate(timeout=5)
            if pidfd is not None:
                try:signal.pidfd_send_signal(pidfd,signal.SIGKILL)
                except ProcessLookupError:pass
                os.close(pidfd)


if __name__=='__main__':unittest.main()
