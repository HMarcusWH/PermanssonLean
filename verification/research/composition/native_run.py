"""Run the fixed native research DAG under a single Linux worker budget.

From a checkout: python -m verification.research.composition.native_run REQUEST OUTPUT
OUTPUT is installed atomically only after both arithmetic passes complete.
"""
import argparse
import ctypes
import errno
import os
import select
import struct
import time
from pathlib import Path
import signal
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
APP = ROOT / 'apps/permansson/application-successor/src'
sys.path.insert(0, str(APP))
sys.path.insert(0, str(ROOT))

from permansson_app.budget import Limits, DEFAULT, limits_from_env
from permansson_app.errors import AppError
from permansson_app.identity import canonical_bytes
from .native_graph import MAX_REQUEST, MAX_WORK, execute


TRAILER = struct.Struct('!8sQQ32s32s')
MAGIC = b'PNATIVE1'


def _single_worker():
    """Disallow new tasks and image replacement for the rest of this process."""
    try:
        lib = ctypes.CDLL('libseccomp.so.2')
    except OSError as exc:
        raise AppError('PLATFORM_UNQUALIFIED', 'single-worker syscall filter unavailable') from exc
    ptr = ctypes.c_void_p
    lib.seccomp_init.argtypes = [ctypes.c_uint32]
    lib.seccomp_init.restype = ptr
    lib.seccomp_syscall_resolve_name.argtypes = [ctypes.c_char_p]
    lib.seccomp_rule_add.argtypes = [ptr, ctypes.c_uint32, ctypes.c_int, ctypes.c_uint]
    lib.seccomp_load.argtypes = lib.seccomp_release.argtypes = [ptr]
    ctx = lib.seccomp_init(0x7fff0000)  # SCMP_ACT_ALLOW
    if not ctx:
        raise AppError('PLATFORM_UNQUALIFIED', 'could not allocate single-worker filter')
    try:
        for name in (b'fork', b'vfork', b'clone', b'clone3', b'execve', b'execveat'):
            number = lib.seccomp_syscall_resolve_name(name)
            if number < 0 or lib.seccomp_rule_add(ctx, 0x00050000 | errno.EPERM, number, 0):
                raise AppError('PLATFORM_UNQUALIFIED', 'required task restriction unavailable')
        if lib.seccomp_load(ctx):
            raise AppError('PLATFORM_UNQUALIFIED', 'single-worker filter refused')
    finally:
        lib.seccomp_release(ctx)


def _worker(request, work):
    _single_worker()
    fd = os.open(request, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    with os.fdopen(fd, 'rb') as source:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise AppError('INPUT_PATH', 'regular request file required')
        raw = source.read(MAX_REQUEST + 1)
    wire, result = execute(raw, work)
    if os.fstat(1).st_size:
        raise AppError('NATIVE_RUN_FAILED', 'unexpected output before verified receipt')
    sys.stdout.buffer.write(wire)
    sys.stdout.buffer.write(TRAILER.pack(MAGIC, len(wire), result['shared_work_units'],
                                         bytes.fromhex(result['request_bytes_sha256']),
                                         bytes.fromhex(result['receipt_bytes_sha256'])))
    sys.stdout.buffer.flush()


def _bounded_worker(command, limits, stage):
    import resource
    # prlimit applies limits before the interpreter starts. No Python callback
    # runs in the pre-exec window, including when multiple callers use threads.
    caps = ((resource.RLIMIT_CPU, 'cpu', limits.cpu_seconds),
            (resource.RLIMIT_AS, 'as', limits.memory_bytes),
            (resource.RLIMIT_FSIZE, 'fsize', min(limits.stream_bytes, limits.output_bytes)),
            (resource.RLIMIT_CORE, 'core', 0))
    arguments = []
    effective = {}
    for key, name, cap in caps:
        soft, hard = resource.getrlimit(key)
        cap = min([cap] + [v for v in (soft, hard) if v != resource.RLIM_INFINITY])
        arguments.append(f'--{name}={cap}:{cap}')
        effective[name] = cap
    start = time.monotonic_ns()
    with subprocess.Popen(['/usr/bin/prlimit', *arguments, '--', *command], stdin=subprocess.DEVNULL,
                          stdout=stage, stderr=subprocess.STDOUT, start_new_session=True,
                          close_fds=True) as child:
        try:
            pidfd = os.pidfd_open(child.pid)
            try:
                remaining = max(0, limits.wall_seconds - (time.monotonic_ns()-start)/1e9)
                if not select.select([pidfd], [], [], remaining)[0]:
                    raise subprocess.TimeoutExpired(command, limits.wall_seconds)
                _, status, usage = os.wait4(child.pid, 0)
                child.returncode = os.waitstatus_to_exitcode(status)
                elapsed = time.monotonic_ns() - start
                if elapsed > limits.wall_seconds * 1_000_000_000:
                    raise subprocess.TimeoutExpired(command, limits.wall_seconds)
                return child.returncode, {'wall_ns': elapsed,
                                          'cpu_us': round((usage.ru_stime + usage.ru_utime) * 1_000_000),
                                          'peak_rss_bytes': usage.ru_maxrss * 1024,
                                          'effective_prlimits': effective}
            finally:
                os.close(pidfd)
        except BaseException:
            child.kill()
            child.wait()
            raise


def run(request, output, *, limits=None, work_limit=MAX_WORK):
    if sys.platform != 'linux' or not hasattr(os, 'pidfd_open'):
        raise AppError('PLATFORM_UNQUALIFIED', 'Linux required for the single-worker profile')
    limits = limits_from_env() if limits is None else limits
    if type(limits) is not Limits or not all(type(v) is int and 0 < v <= getattr(DEFAULT, k)
                                             for k, v in vars(limits).items()):
        raise AppError('BUDGET_INPUT', 'limits must be positive and within profile ceilings')
    if type(work_limit) is not int or not 0 < work_limit <= MAX_WORK:
        raise AppError('BUDGET_INPUT', 'invalid cumulative arithmetic budget')
    request, output = Path(request).absolute(), Path(output).absolute()
    # stdout, stderr and the staged result share ONE open file description and one byte ceiling.
    launcher = ('import os,sys,ctypes; '
                'libc=ctypes.CDLL(None); '
                'os._exit(125) if libc.prctl(1,9,0,0,0) or os.getppid()!=int(sys.argv[5]) else None; '
                'sys.path[:0]=sys.argv[1:3]; '
                'from verification.research.composition.native_run import _worker; '
                '_worker(sys.argv[3],int(sys.argv[4]))')
    with tempfile.NamedTemporaryFile(dir=output.parent, prefix='.native-staged-') as stage:
        command = [sys.executable, '-I', '-B', '-c', launcher, str(ROOT), str(APP),
                   str(request), str(work_limit), str(os.getpid())]
        code, metrics = _bounded_worker(command, limits, stage)
        if code:
            stage.seek(0, os.SEEK_END)
            size = stage.tell()
            stage.seek(max(0, size - 512))
            detail = stage.read().decode('utf-8', 'replace')
            raise AppError('NATIVE_RUN_FAILED', f'worker exit {code}: {detail}')
        size = os.fstat(stage.fileno()).st_size
        if size <= TRAILER.size:
            raise AppError('NATIVE_RUN_FAILED', 'missing verified output')
        stage.seek(-TRAILER.size, os.SEEK_END)
        magic, length, used, request_hash, receipt_hash = TRAILER.unpack(stage.read(TRAILER.size))
        if magic != MAGIC or length != size - TRAILER.size or not 0 < used <= work_limit:
            raise AppError('NATIVE_RUN_FAILED', 'inconsistent staged result')
        report = {'format': 'Permansson.Research.NativeFiniteRun.v1',
                  'profile': 'LinuxSingleWorker.v1', 'request_sha256': request_hash.hex(),
                  'receipt_sha256': receipt_hash.hex(), 'configured_limits': vars(limits),
                  'work_limit': work_limit, 'shared_work_units': used, 'receipt_bytes': length,
                  'worker_stream_bytes': size, **metrics}
        if size + len(canonical_bytes(report)) + 1 > min(limits.stream_bytes, limits.output_bytes):
            raise AppError('BUDGET_OUTPUT', 'aggregate stream and supervisor report limit exceeded')
        stage.truncate(length)
        os.link(stage.name, output)  # same filesystem; no overwrites even in a concurrent race
        return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('request', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--work-limit', type=int, default=MAX_WORK)
    args = parser.parse_args()
    def cancel(signum, frame):
        raise KeyboardInterrupt
    signal.signal(signal.SIGTERM, cancel)
    try:
        report = run(args.request, args.output, work_limit=args.work_limit)
        sys.stdout.buffer.write(canonical_bytes(report) + b'\n')
    except (AppError, OSError, subprocess.TimeoutExpired) as exc:
        parser.exit(1, f'{exc}\n')


if __name__ == '__main__':
    main()
