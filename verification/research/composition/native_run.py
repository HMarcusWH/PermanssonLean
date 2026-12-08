"""Run the fixed native research DAG under a single Linux worker budget.

From a checkout: python -m verification.research.composition.native_run REQUEST OUTPUT
OUTPUT is installed atomically only after both arithmetic passes complete.
"""
import argparse
import ctypes
import errno
import json
import os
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
from .native_graph import MAX_REQUEST, MAX_WORK, execute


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
    wire, _ = execute(raw, work)
    sys.stdout.buffer.write(wire)
    sys.stdout.buffer.flush()


def _start_limits(limits, byte_cap, parent):
    import resource
    # The worker inherits these limits across interpreter startup and every calculation.
    def apply():
        for key, cap in ((resource.RLIMIT_CPU, limits.cpu_seconds),
                         (resource.RLIMIT_AS, limits.memory_bytes),
                         (resource.RLIMIT_FSIZE, byte_cap), (resource.RLIMIT_CORE, 0)):
            _, previous = resource.getrlimit(key)
            cap = cap if previous == resource.RLIM_INFINITY else min(previous, cap)
            resource.setrlimit(key, (cap, cap))
        libc = ctypes.CDLL(None)
        if libc.prctl(1, signal.SIGKILL, 0, 0, 0) or os.getppid() != parent:
            os._exit(125)
    return apply


def run(request, output, *, limits=None, work_limit=MAX_WORK):
    if sys.platform != 'linux':
        raise AppError('PLATFORM_UNQUALIFIED', 'Linux required for the single-worker profile')
    limits = limits_from_env() if limits is None else limits
    if type(limits) is not Limits or not all(type(v) is int and 0 < v <= getattr(DEFAULT, k)
                                             for k, v in vars(limits).items()):
        raise AppError('BUDGET_INPUT', 'limits must be positive and within profile ceilings')
    if type(work_limit) is not int or not 0 < work_limit <= MAX_WORK:
        raise AppError('BUDGET_INPUT', 'invalid cumulative arithmetic budget')
    request, output = Path(request).absolute(), Path(output).absolute()
    # stdout, stderr and the staged result share ONE open file description and one byte ceiling.
    cap = min(limits.stream_bytes, limits.output_bytes)
    launcher = ('import sys;sys.path[:0]=sys.argv[1:3];'
                'from verification.research.composition.native_run import _worker;'
                '_worker(sys.argv[3],int(sys.argv[4]))')
    with tempfile.NamedTemporaryFile(dir=output.parent, prefix='.native-staged-') as stage:
        with subprocess.Popen([sys.executable, '-I', '-B', '-c', launcher, str(ROOT), str(APP),
                               str(request), str(work_limit)], stdin=subprocess.DEVNULL,
                              stdout=stage, stderr=subprocess.STDOUT, start_new_session=True,
                              close_fds=True, preexec_fn=_start_limits(limits, cap, os.getpid())) as child:
            try:
                code = child.wait(timeout=limits.wall_seconds)
            except BaseException:
                child.kill()
                child.wait()
                raise
        if code:
            stage.seek(0, os.SEEK_END)
            size = stage.tell()
            stage.seek(max(0, size - 512))
            detail = stage.read().decode('utf-8', 'replace')
            raise AppError('NATIVE_RUN_FAILED', f'worker exit {code}: {detail}')
        stage.seek(0)
        # Fail closed if an unexpected diagnostic shares the stream with a receipt.
        from permansson_app.strict_json import strict_loads
        from .native_graph import RECEIPT
        receipt = strict_loads(stage.read(cap + 1), max_bytes=cap)
        if type(receipt) is not dict or receipt.get('format') != RECEIPT:
            raise AppError('NATIVE_RUN_FAILED', 'missing complete receipt')
        os.link(stage.name, output)  # same filesystem; no overwrites even in a concurrent race


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('request', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--work-limit', type=int, default=MAX_WORK)
    args = parser.parse_args()
    try:
        run(args.request, args.output, work_limit=args.work_limit)
    except (AppError, OSError, subprocess.TimeoutExpired) as exc:
        parser.exit(1, f'{exc}\n')


if __name__ == '__main__':
    main()
