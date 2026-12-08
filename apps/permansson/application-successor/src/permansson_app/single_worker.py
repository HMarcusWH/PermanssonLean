"""Linux resource bounds shared by checkout-backed candidate computations."""
import ctypes
import errno
import os
import select
import subprocess
import time

from .errors import AppError


def single_worker():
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


def bounded_worker(command, limits, stage):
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
