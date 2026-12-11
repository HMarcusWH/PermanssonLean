"""Privileged, static-ELF-only kernel qualification candidate; never admission.

This explicit local receiver API is separate from execute_registered_pipeline.
It requires an already delegated cgroup and sealed root-owned directories. It
never creates a namespace or changes privileges in the caller: those operations
are confined to a stopped child, after attachment to the run's cgroup. Dynamic
ELF, Python, Lean, Node, source fetching and arbitrary filesystem outputs are
outside this candidate. See docs/STATIC_SUPERVISOR_CANDIDATE.md.
"""
from __future__ import annotations

import ctypes
import errno
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import resource
import select
import selectors
import signal
import stat
import struct
import time

from ..errors import AppError
from .aggregate_budget_v2 import AggregateLimits, require
from .worker_supervisor_v2 import CgroupBudgetDomain, ReceiverProgram

UID_LOCK_ROOT = Path("/run/permansson-static-qualification-uids")
MAX_IMAGE = 16 * 1024**2
# Linux UAPI values also cover CPython builds which omit these fcntl names.
F_ADD_SEALS = getattr(fcntl, "F_ADD_SEALS", 1033)
ALL_FILE_SEALS = 1 | 2 | 4 | 8
ROLES = ("producer", "provider", "native_verifier", "independent_checker", "finalize")
AUTHORITY = dict(aggregate_enforcement_qualified=False, production_qualified=False,
                 release_authorized=False, independent_acceptance=False,
                 external_provider_admission=False)
# Linux x86_64 ABI. clone is handled separately; namespace creation is forbidden.
SYSCALLS = frozenset((0, 1, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 24, 25, 28, 32, 33, 35, 39, 57, 58, 59, 60, 61, 62, 63, 72,
    79, 89, 96, 97, 98, 99, 102, 104, 107, 108, 109, 110, 111, 112, 121,
    158, 186, 202, 204, 218, 228, 229, 230, 231, 234, 257, 262, 273, 302,
    318, 322, 334))
CLONE_FORBIDDEN = 0x7E02A080  # NEW{TIME,NS,CGROUP,UTS,IPC,USER,PID,NET}, PTRACE, PARENT


def static_elf(raw: bytes) -> dict:
    """Reject interpreters, dynamic sections, other ABIs and malformed tables."""
    require(type(raw) is bytes and 64 <= len(raw) <= MAX_IMAGE, "STATIC_IMAGE", "bounded ELF bytes required")
    require(raw[:7] == b"\x7fELF\x02\x01\x01", "STATIC_IMAGE", "ELF64 little-endian v1 required")
    fields = struct.unpack_from("<HHIQQQIHHHHHH", raw, 16)
    kind, machine, version, entry, offset, _, _, ehsize, phsize, count, *_ = fields
    require((kind, machine, version, ehsize, phsize) == (2, 62, 1, 64, 56) and
            entry > 0 and 1 <= count <= 256 and offset >= 64 and
            offset + count * phsize <= len(raw), "STATIC_IMAGE", "unsupported executable ABI or program table")
    load = False
    for index in range(count):
        tag, flags, start, _, _, size, memory, _ = struct.unpack_from("<IIQQQQQQ", raw, offset + index * phsize)
        require(tag not in (2, 3) and start + size <= len(raw) and size <= memory,
                "STATIC_IMAGE", "dynamic/interpreted or malformed segment")
        require(tag != 0x6474E551 or not flags & 1, "STATIC_IMAGE", "executable stack unsupported")
        load |= tag == 1
    require(load, "STATIC_IMAGE", "executable has no load segment")
    return {"sha256": sha256(raw).hexdigest(), "bytes": len(raw), "abi": "linux-x86_64-static-et-exec"}


def open_static_program(program: ReceiverProgram, charge_work=None):
    """Return the same inspected FD which the launcher executes, not a pathname."""
    require(type(program) is ReceiverProgram and program.owner_uid == 0,
            "STATIC_IMAGE", "root-owned receiver-selected program required")
    require(program.path == program.path.resolve(), "STATIC_IMAGE", "linked executable path")
    parent = CgroupBudgetDomain._open_sealed_directory(program.path.parent)
    fd = None
    try:
        fd = os.open(program.path.name, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW, dir_fd=parent)
        before = os.fstat(fd)
        require(stat.S_ISREG(before.st_mode) and before.st_uid == 0 and
                not before.st_mode & 0o6022 and before.st_mode & 0o111 and
                64 <= before.st_size <= MAX_IMAGE, "STATIC_IMAGE", "unsealed executable mode or owner")
        raw = bytearray()
        while len(raw) <= MAX_IMAGE:
            block = os.read(fd, min(65536, MAX_IMAGE + 1 - len(raw)))
            if not block: break
            if charge_work is not None: charge_work(len(block))
            raw.extend(block)
        identity = static_elf(bytes(raw))
        after = os.fstat(fd)
        require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
                (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns) and
                identity["sha256"] == program.sha256, "STATIC_IMAGE", "executable changed or hash differs")
        # Immutable execution bytes survive a concurrent privileged source update.
        image = os.memfd_create("permansson-static-image", os.MFD_CLOEXEC | os.MFD_ALLOW_SEALING | 0x0010)
        try:
            offset = 0
            while offset < len(raw): offset += os.write(image, raw[offset:])
            os.fchmod(image, 0o555)
            fcntl.fcntl(image, F_ADD_SEALS, ALL_FILE_SEALS)
            os.lseek(image, 0, os.SEEK_SET)
            os.close(fd); fd = None
            return image, {**identity, "source_device": before.st_dev, "source_inode": before.st_ino,
                           "sealed_execution_bytes": True, "identifier": program.identifier}
        except BaseException:
            os.close(image)
            raise
    except BaseException:
        if fd is not None: os.close(fd)
        raise
    finally:
        os.close(parent)


def seccomp_instructions(*, dynamic_runtime=False):
    """A fixed allowlist, architecture check and restricted fork-style clone."""
    allow, deny, kill = 0x7FFF0000, 0x00050000 | errno.EPERM, 0x80000000
    # LD arch; JEQ x86_64; RET KILL; LD nr; reject x32; branch clone.
    rows = [(0x20, 0, 0, 4), (0x15, 1, 0, 0xC000003E), (0x06, 0, 0, kill),
            (0x20, 0, 0, 0), (0x35, 0, 1, 0x40000000), (0x06, 0, 0, kill),
            (0x15, 0, 4, 56), (0x20, 0, 0, 16), (0x45, 0, 1, CLONE_FORBIDDEN),
            (0x06, 0, 0, deny), (0x06, 0, 0, allow)]
    # HugeTLB may be outside the memory controller on some kernels. Reject it.
    rows += [(0x15, 0, 4, 9), (0x20, 0, 0, 40), (0x45, 0, 1, 0x40000),
             (0x06, 0, 0, deny), (0x06, 0, 0, allow)]
    # Dynamic, read-only runtimes need directory enumeration, pipes and event
    # polling. Network, mounts, ptrace, io_uring, memfd creation and chmod stay
    # denied. The private root is mounted read-only before this filter applies.
    extra = {22, 23, 137, 138, 217, 232, 233, 267, 269, 270, 271, 281, 284,
             286, 287, 290, 291, 292, 293, 294, 295, 296, 332} if dynamic_runtime else set()
    for number in sorted((SYSCALLS | extra) - {9}):
        rows += [(0x15, 0, 1, number), (0x06, 0, 0, allow)]
    # clone3 callers can fall back to the argument-filtered legacy clone.
    rows += [(0x15, 0, 1, 435), (0x06, 0, 0, 0x00050000 | errno.ENOSYS), (0x06, 0, 0, deny)]
    return rows


def _libc():
    return ctypes.CDLL(None, use_errno=True)


def _checked(result, action):
    if result != 0:
        raise OSError(ctypes.get_errno(), action)


def _prctl(option, arg=0):
    _checked(_libc().prctl(ctypes.c_int(option), ctypes.c_ulong(arg), 0, 0, 0), "prctl")


def _install_seccomp(*, dynamic_runtime=False):
    class Filter(ctypes.Structure):
        _fields_ = [("code", ctypes.c_ushort), ("jt", ctypes.c_ubyte), ("jf", ctypes.c_ubyte), ("k", ctypes.c_uint)]
    class Program(ctypes.Structure):
        _fields_ = [("length", ctypes.c_ushort), ("filters", ctypes.POINTER(Filter))]
    rows = seccomp_instructions(dynamic_runtime=dynamic_runtime)
    filters = (Filter * len(rows))(*(Filter(*row) for row in rows))
    program = Program(len(rows), filters)
    _checked(_libc().prctl(22, 2, ctypes.byref(program), 0, 0), "seccomp filter")


def _close_except(keep):
    # Enumerate before entering the private filesystem; do not retain /proc FDs.
    for name in os.listdir("/proc/self/fd"):
        fd = int(name)
        if fd not in keep:
            try: os.close(fd)
            except OSError as exc:
                if exc.errno != errno.EBADF: raise


def _mapped_descriptors(mapping):
    copies = [(dest, fcntl.fcntl(source, fcntl.F_DUPFD_CLOEXEC, 16)) for dest, source in mapping.items()]
    try:
        for dest, source in copies: os.dup2(source, dest, inheritable=dest < 4)
    finally:
        for _, source in copies: os.close(source)
    _close_except(set(mapping))


def _arm_parent_death(parent_pid):
    _prctl(1, signal.SIGKILL)
    require(os.getppid() == parent_pid, "STATIC_LAUNCH", "receiver died before launcher setup")


def _launch(image_fd, input_fd, outputs, root, uid, gid, argv, parent_pid, *, dynamic_runtime=False):
    """Trusted child setup. No untrusted instruction runs before SIGCONT."""
    try:
        _arm_parent_death(parent_pid)  # Covers setup and SIGSTOP before attachment.
        _mapped_descriptors({0: input_fd, 1: outputs[0], 2: outputs[1], 3: outputs[2], 4: image_fd})
        os.kill(os.getpid(), signal.SIGSTOP)
        libc = _libc()
        _checked(libc.unshare(0x00020000 | 0x40000000), "private mount/network namespaces")
        _checked(libc.mount(None, b"/", None, ctypes.c_ulong(0x4000 | 0x40000), None), "private mount propagation")
        path = os.fsencode(root)
        _checked(libc.mount(path, path, None, ctypes.c_ulong(4096 | 16384), None), "private root bind")
        _checked(libc.mount(None, path, None, ctypes.c_ulong(32 | 4096 | 1 | 2 | 4 | 8), None), "read-only private root")
        os.chroot(root); os.chdir("/"); os.umask(0o077)
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
        resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0))
        _prctl(38, 1)  # NO_NEW_PRIVS before exec; inherited by descendants.
        _prctl(8, 0)   # Do not keep permitted capabilities after dropping UID.
        _prctl(47, 4)  # Clear all ambient capabilities before dropping identities.
        for capability in range(64):
            result = libc.prctl(24, capability, 0, 0, 0)
            if result and ctypes.get_errno() != errno.EINVAL: _checked(result, "capability bounding set")
        os.setgroups([]); os.setresgid(gid, gid, gid); os.setresuid(uid, uid, uid)
        require(os.getresuid() == (uid,) * 3 and os.getresgid() == (gid,) * 3 and not os.getgroups(),
                "STATIC_PRIVILEGE", "privilege drop did not persist")
        _arm_parent_death(parent_pid)  # setresuid clears PDEATHSIG; re-arm and recheck.
        _prctl(4, 0)  # DUMPABLE: same-UID ptrace is not part of this candidate.
        _install_seccomp(dynamic_runtime=dynamic_runtime)
        os.execve(4, argv, {"LANG": "C", "LC_ALL": "C", "PERMANSSON_ARTIFACT_FD": "3"})
    except BaseException:
        try: os.write(2, b"receiver static launcher setup failed\n")
        except BaseException: pass
        os._exit(126)


def _kernel_kill(directory):
    fd = os.open("cgroup.kill", os.O_WRONLY | os.O_CLOEXEC | os.O_NOFOLLOW, dir_fd=directory)
    try: require(os.write(fd, b"1\n") == 2, "STATIC_WATCHDOG", "incomplete cgroup kill")
    finally: os.close(fd)
    end = time.monotonic() + 5
    while True:
        events = CgroupBudgetDomain._read_at(directory, "cgroup.events")
        if "populated 0" in events.splitlines():
            # The watchdog cannot reap sibling workers. The receiver (or host
            # init after its death) releases zombie PID charges separately.
            return
        require(time.monotonic() < end, "STATIC_WATCHDOG", "cgroup remains populated")
        time.sleep(0.01)


def _watchdog(directory, lifetime, report, limits, initial_ns, uid_lock):
    # Separate session: killing the receiver's process group cannot kill this guard.
    try:
        os.setsid(); _close_except({directory, lifetime, report, uid_lock})
        CgroupBudgetDomain._require_cgroup2(directory)
        os.write(report, b"R")
        while True:
            if select.select([lifetime], [], [], 0.005)[0] and not os.read(lifetime, 1): break
            cpu = dict(line.split() for line in CgroupBudgetDomain._read_at(directory, "cpu.stat").splitlines())
            memory = dict(line.split() for line in CgroupBudgetDomain._read_at(directory, "memory.events").splitlines())
            pids = dict(line.split() for line in CgroupBudgetDomain._read_at(directory, "pids.events").splitlines())
            if (time.monotonic_ns() - initial_ns > limits.wall_ns or int(cpu["usage_usec"]) > limits.cpu_us or
                any(int(memory[key]) for key in ("max", "oom", "oom_kill")) or int(pids["max"]) > 0):
                _kernel_kill(directory)
                try: os.write(report, b"X")
                except BrokenPipeError: pass
                os._exit(124)
        _kernel_kill(directory)
        try: os.write(report, b"K")
        except BrokenPipeError: pass  # The supervisor may have been killed.
        os._exit(0)
    except BaseException:
        try: _kernel_kill(directory)
        except BaseException: pass
        try: os.write(report, b"F")
        except BaseException: pass
        os._exit(125)


def lock_worker_identity(worker_uid):
    """One fixed sealed registry across every receiver runtime directory."""
    require(type(worker_uid) is int and 65536 <= worker_uid < 2**31,
            "STATIC_PRIVILEGE", "invalid dedicated worker identity")
    directory = CgroupBudgetDomain._open_sealed_directory(UID_LOCK_ROOT)
    fd = None
    try:
        fd = os.open("uid-" + str(worker_uid) + ".lock", os.O_RDWR | os.O_CREAT | os.O_CLOEXEC | os.O_NOFOLLOW,
                     0o600, dir_fd=directory)
        info = os.fstat(fd)
        require(stat.S_ISREG(info.st_mode) and info.st_uid == 0 and not info.st_mode & 0o077,
                "STATIC_PRIVILEGE", "unsealed worker identity lock")
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return fd
    except BaseException:
        if fd is not None: os.close(fd)
        raise
    finally: os.close(directory)


class OutputBoundary:
    """Three streams, one run-level byte/work budget, including failed attempts."""
    def __init__(self, ledger):
        self.ledger = ledger
        self.buffers = {name: bytearray() for name in ("stdout", "stderr", "artifact")}

    def accept(self, name, raw):
        require(name in self.buffers and type(raw) is bytes, "STATIC_OUTPUT", "unknown output stream")
        self.ledger.charge_output(len(raw))
        self.ledger.charge_work(len(raw))
        self.buffers[name].extend(raw)

    def result(self):
        return {key: bytes(value) for key, value in self.buffers.items()}


class StaticSupervisorCandidate:
    """Explicit privileged qualification API; no installed provider is admitted.

    A caller must be a single-threaded, trusted receiver. Expected artifact
    hashes are receiver-selected literal checks, not mathematical certificates.
    A successful five-stage fixture can be atomically published for review.
    """
    def __init__(self, delegation: Path, runtime_parent: Path, *, worker_uid: int,
                 worker_gid: int, limits: AggregateLimits | None = None):
        require(platform.system() == "Linux" and platform.machine() == "x86_64" and
                os.geteuid() == 0 and len(os.listdir("/proc/self/task")) == 1 and
                os.execve in os.supports_fd, "PLATFORM_UNQUALIFIED", "single-threaded privileged Linux x86_64 receiver required")
        require(type(worker_uid) is int and type(worker_gid) is int and
                65536 <= worker_uid < 2**31 and 65536 <= worker_gid < 2**31,
                "STATIC_PRIVILEGE", "dedicated high worker UID/GID required")
        self.domain = None; self.root = None; self.watchdog_pid = None
        self.lifetime = self.watch_report = self.parent_fd = self.uid_lock = None
        self.closed = False; self.results = []; self.last_outputs = None
        self.uid, self.gid = worker_uid, worker_gid
        try:
            runtime_parent = Path(runtime_parent).absolute()
            require(runtime_parent == runtime_parent.resolve(), "STATIC_RUNTIME", "linked runtime root")
            self.parent_fd = CgroupBudgetDomain._open_sealed_directory(runtime_parent)
            self.uid_lock = lock_worker_identity(worker_uid)
            for count, path in enumerate(Path("/proc").glob("[0-9]*/status")):
                require(count < 65536, "STATIC_PRIVILEGE", "receiver process census exceeds bound")
                try: text = path.read_text()
                except FileNotFoundError: continue
                for line in text.splitlines():
                    if line.startswith("Uid:"):
                        require(str(worker_uid) not in line.split()[1:], "STATIC_PRIVILEGE", "worker UID is already in use")
            self.domain = CgroupBudgetDomain(Path(delegation), limits or AggregateLimits())
            self.root = runtime_parent / ("run-" + self.domain.run_id)
            os.mkdir(self.root.name, 0o555, dir_fd=self.parent_fd)
            self._start_watchdog()  # Readiness is mandatory before any worker fork.
        except BaseException:
            self.close()
            raise

    def _start_watchdog(self):
        read_end, write_end = os.pipe2(os.O_CLOEXEC)
        try:
            report_read, report_write = os.pipe2(os.O_CLOEXEC)
        except BaseException:
            os.close(read_end); os.close(write_end)
            raise
        try:
            pid = os.fork()
            if pid == 0: _watchdog(self.domain._fd, read_end, report_write, self.domain.limits, self.domain.initial.monotonic_ns, self.uid_lock)
            self.watchdog_pid, self.lifetime, self.watch_report = pid, write_end, report_read
            os.close(read_end); os.close(report_write)
            require(bool(select.select([report_read], [], [], 5)[0]) and os.read(report_read, 1) == b"R",
                    "STATIC_WATCHDOG", "watchdog not ready; no worker admitted")
        except BaseException:
            for fd in (read_end, report_write):
                try: os.close(fd)
                except OSError: pass
            if self.watchdog_pid is None:
                for fd in (write_end, report_read):
                    try: os.close(fd)
                    except OSError: pass
            raise

    def _watchdog_alive(self):
        require(self.watchdog_pid is not None, "STATIC_WATCHDOG", "watchdog is absent")
        got, _ = os.waitpid(self.watchdog_pid, os.WNOHANG)
        if got:
            self.watchdog_pid = None  # Already reaped: never signal a recycled PID.
            marker = os.read(self.watch_report, 1)
            if marker == b"X":
                self.domain.sample()  # Authenticate and charge the exhaustion before reporting it.
                raise AppError("STATIC_WATCHDOG", "watchdog exhaustion counters did not agree")
            raise AppError("STATIC_WATCHDOG", "watchdog exited before run cleanup")

    def _open_program(self, program):
        return open_static_program(program, self.domain.ledger.charge_work)

    def _launch_worker(self, image, input_fd, outputs, argv, parent_pid):
        _launch(image, input_fd, outputs, self.root, self.uid, self.gid, argv, parent_pid)

    def receiver_step(self, role, operation):
        """Run fixed trusted receiver logic under the same stage/work ledger.

        The whole-pipeline wrapper must contain this receiver process when
        kernel accounting for its CPU and memory is required. This method alone
        makes no such claim, and never accepts code from a provider request.
        """
        require(not self.closed and callable(operation), "STATIC_REQUEST", "trusted receiver operation required")
        self._watchdog_alive(); self.domain.sample()
        self.domain.ledger.begin_attempt(role)
        try:
            value = operation()
            require(type(value) is bytes, "STATIC_OUTPUT", "receiver step must return bounded literal bytes")
            boundary = OutputBoundary(self.domain.ledger)
            boundary.accept("artifact", value)
            self.domain.sample()
            self.domain.ledger.finish_attempt(exit_code=0, independent_check_passed=True)
            self.last_outputs = boundary.result()
            self.results.append({"role": role, "status": "RECEIVER_CHECK_OBSERVED_PASS",
                                 "artifact_sha256": sha256(value).hexdigest(), **AUTHORITY})
            return value
        except BaseException:
            self.domain.kill_and_wait()
            if self.domain.ledger.snapshot()["status"] == "IN_PROGRESS": self.domain.ledger.cancel()
            raise

    def attempt(self, role, program, arguments=(), *, input_bytes=b"", expected_artifact_sha256=None,
                cancellation_fd=None, output_checker=None, artifact_stream="artifact"):
        require(not self.closed and role in ROLES and type(arguments) is tuple and len(arguments) <= 16 and
                all(type(arg) is str and "\0" not in arg and len(arg.encode()) <= 1024 for arg in arguments),
                "STATIC_REQUEST", "invalid static qualification attempt")
        require(type(input_bytes) is bytes and len(input_bytes) <= self.domain.limits.output_bytes
                and artifact_stream in ("artifact", "stdout"), "STATIC_REQUEST", "bounded input and explicit artifact stream required")
        require((expected_artifact_sha256 is None) != (output_checker is None),
                "STATIC_REQUEST", "choose one receiver hash or trusted semantic checker")
        require((output_checker is None or callable(output_checker)) and
                (expected_artifact_sha256 is None or type(expected_artifact_sha256) is str
                 and len(expected_artifact_sha256) == 64 and all(c in "0123456789abcdef" for c in expected_artifact_sha256)),
                "STATIC_REQUEST", "invalid receiver output obligation")
        self._watchdog_alive()
        image = None
        pipes = []; input_fd = None; pid = None; reaped = False; child_status = None
        def reap_owned_child():
            nonlocal reaped, child_status
            if pid is not None and not reaped:
                got, status = os.waitpid(pid, os.WNOHANG)
                if got: reaped, child_status = True, status
        boundary = OutputBoundary(self.domain.ledger)
        try:
            self.domain.ledger.begin_attempt(role)
            image, identity = self._open_program(program)
            self.domain.ledger.charge_work(len(input_bytes))
            input_fd = os.memfd_create("permansson-input", os.MFD_CLOEXEC | os.MFD_ALLOW_SEALING)
            offset = 0
            while offset < len(input_bytes): offset += os.write(input_fd, input_bytes[offset:])
            os.fchmod(input_fd, 0o400)  # Root-owned, non-executable input even via execveat.
            require(os.fstat(input_fd).st_uid == 0 and stat.S_IMODE(os.fstat(input_fd).st_mode) == 0o400,
                    "STATIC_INPUT", "input is not sealed against worker execution/mode changes")
            fcntl.fcntl(input_fd, F_ADD_SEALS, ALL_FILE_SEALS)
            os.lseek(input_fd, 0, os.SEEK_SET)
            for _ in range(3): pipes.append(os.pipe2(os.O_CLOEXEC))
            parent_pid = os.getpid()
            pid = os.fork()
            if pid == 0:
                self._launch_worker(image, input_fd, [pair[1] for pair in pipes],
                                    (program.identifier, *arguments), parent_pid)
            self.domain.set_owned_child_reaper(reap_owned_child)
            # Parent only; bounded stop handshake before cgroup attachment.
            end = time.monotonic() + 5
            while True:
                got, status = os.waitpid(pid, os.WNOHANG | os.WUNTRACED)
                if got:
                    reaped = not os.WIFSTOPPED(status)
                    if reaped: child_status = status
                    require(os.WIFSTOPPED(status) and os.WSTOPSIG(status) == signal.SIGSTOP,
                            "STATIC_LAUNCH", "launcher failed before attachment")
                    break
                require(time.monotonic() < end, "STATIC_LAUNCH", "launcher stop handshake timed out")
                self._watchdog_alive(); time.sleep(0.005)
            self.domain.attach_stopped_child(pid)
            for _, write_end in pipes: os.close(write_end)
            pipes = [(read_end, None) for read_end, _ in pipes]
            self._watchdog_alive(); os.kill(pid, signal.SIGCONT)
            reason = None; exit_code = None
            with selectors.DefaultSelector() as selector:
                for (fd, _), name in zip(pipes, boundary.buffers):
                    os.set_blocking(fd, False); selector.register(fd, selectors.EVENT_READ, name)
                if cancellation_fd is not None: selector.register(cancellation_fd, selectors.EVENT_READ, "cancel")
                while exit_code is None or any(key.data != "cancel" for key in selector.get_map().values()):
                    self._watchdog_alive(); self.domain.sample()
                    for key, _ in selector.select(0.005):
                        require(key.data != "cancel", "STATIC_CANCELLED", "receiver cancelled the entire run")
                        block = os.read(key.fd, 65536)
                        if block: boundary.accept(key.data, block)
                        else: selector.unregister(key.fd)
                    if exit_code is None:
                        reap_owned_child()
                        if reaped:
                            exit_code = os.waitstatus_to_exitcode(child_status)
                            if self.domain.observe().populated:
                                reason = "DESCENDANTS_AFTER_LEADER_EXIT"
                                self.domain.kill_and_wait()
                self.domain.sample()
            outputs = boundary.result()
            accepted = False
            if exit_code == 0 and reason is None:
                selected = outputs[artifact_stream]
                accepted = (sha256(selected).hexdigest() == expected_artifact_sha256 if output_checker is None
                            else output_checker(selected) is True)
                self.domain.sample()  # Receiver verification time remains inside the wall budget.
            passed = self.domain.ledger.finish_attempt(exit_code=exit_code, independent_check_passed=accepted)
            result = {"role": role, "status": "LITERAL_OBSERVED_PASS" if passed else "EXECUTION_FAILURE",
                      "exit_code": exit_code, "reason": reason, "program": identity,
                      "output_sha256": {name: sha256(value).hexdigest() for name, value in outputs.items()},
                      "output_bytes": {name: len(value) for name, value in outputs.items()},
                      "cgroup_empty": not self.domain.observe().populated, **AUTHORITY}
            self.results.append(result); self.last_outputs = outputs
            self.last_artifact = outputs[artifact_stream]
            return result
        except BaseException:
            if self.domain is not None:
                try: self.domain.kill_and_wait()
                finally:
                    if self.domain.ledger.snapshot()["status"] == "IN_PROGRESS": self.domain.ledger.cancel()
            raise
        finally:
            self.domain.set_owned_child_reaper(None)
            if pid is not None and not reaped:
                try: os.kill(pid, signal.SIGKILL)
                except ProcessLookupError: pass
                try: os.waitpid(pid, 0)
                except ChildProcessError: pass
            for pair in pipes:
                for fd in pair:
                    if fd is not None:
                        try: os.close(fd)
                        except OSError: pass
            for fd in (image, input_fd):
                if fd is not None: os.close(fd)

    def publish(self, parent: Path, name: str):
        """Publish a directory once, after every role, guard cleanup and emptiness."""
        require(type(name) is str and name and len(name) <= 96 and
                all(c in "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_-" for c in name),
                "STATIC_PUBLICATION", "bounded receiver publication name required")
        require(not self.closed and self.last_outputs is not None, "STATIC_PUBLICATION", "no completed candidate")
        self.domain.sample()
        require(self.domain.ledger._next_role == len(ROLES) and self.domain.ledger._active is None,
                "AGGREGATE_INCOMPLETE", "all five literal stages must pass before publication")
        before = self.domain.ledger.snapshot()
        accounting = {**before, "status": "OBSERVATIONS_COMPLETE_NOT_ENFORCEMENT"}
        report = {"format": "Permansson.StaticSupervisorCandidate.v2", "status": "LOCAL_STATIC_FIXTURE_OBSERVED_REVIEW_REQUIRED",
                  "runtime": "STATIC_ELF_ONLY_NO_DYNAMIC_PROVIDERS",
                  "resource_scope": "WORKER_DESCENDANT_CGROUP_WITH_SEPARATELY_BOUNDED_RECEIVER_OVERHEAD",
                  "cpu_cutoff": "SAMPLED_CUMULATIVE_COUNTER_WITH_RATE_LIMIT_NOT_ZERO_OVERSHOOT", "attempts": self.results,
                  "accounting": accounting, **AUTHORITY}
        # Solve the small decimal-length fixed point before charging metadata.
        for _ in range(16):
            raw = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
            charged = before["output_bytes"] + len(raw)
            work = before["receiver_work_units"] + len(raw)
            if accounting["output_bytes"] == charged and accounting["receiver_work_units"] == work: break
            accounting["output_bytes"], accounting["receiver_work_units"] = charged, work
        else: raise AppError("STATIC_PUBLICATION", "metadata byte accounting did not converge")
        try:
            self.domain.ledger.charge_output(len(raw))
            self.domain.ledger.charge_work(len(raw))
            require(self.domain.ledger.seal_observations() == accounting, "STATIC_PUBLICATION", "metadata ledger differs")
        except BaseException:
            self.close()
            raise
        artifact = self.last_outputs["artifact"]
        self.close()  # includes the independent watchdog's cgroup-empty acknowledgement
        directory = CgroupBudgetDomain._open_sealed_directory(Path(parent).absolute())
        staging = "." + name + "." + accounting["run_id"]
        made = False
        try:
            os.mkdir(staging, 0o700, dir_fd=directory); made = True
            stage = os.open(staging, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC | os.O_NOFOLLOW, dir_fd=directory)
            try:
                for filename, content in (("report.json", raw), ("artifact.bin", artifact)):
                    fd = os.open(filename, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC | os.O_NOFOLLOW, 0o600, dir_fd=stage)
                    try:
                        offset = 0
                        while offset < len(content): offset += os.write(fd, content[offset:])
                        os.fsync(fd)
                    finally: os.close(fd)
                os.fsync(stage)
                # renameat2(RENAME_NOREPLACE) is atomic and never replaces an existing result.
                _checked(_libc().syscall(316, directory, os.fsencode(staging), directory, os.fsencode(name), 1), "atomic no-replace publication")
                made = False; os.fsync(directory)
            finally: os.close(stage)
        finally:
            if made:
                for filename in ("report.json", "artifact.bin"):
                    try: os.unlink(staging + "/" + filename, dir_fd=directory)
                    except FileNotFoundError: pass
                os.rmdir(staging, dir_fd=directory)
            os.close(directory)
        return report

    def close(self):
        if self.closed: return
        error = None
        try:
            if self.domain is not None: self.domain.kill_and_wait()
        except BaseException as exc: error = exc
        if self.lifetime is not None:
            os.close(self.lifetime); self.lifetime = None
        if self.watchdog_pid is not None:
            try:
                ready = select.select([self.watch_report], [], [], 6)[0]
                require(bool(ready) and os.read(self.watch_report, 1) == b"K", "STATIC_WATCHDOG", "watchdog did not confirm empty cgroup")
                expected_pid = self.watchdog_pid
                pid, status = os.waitpid(expected_pid, 0)
                self.watchdog_pid = None  # The child is reaped; never signal a reused PID.
                require(pid == expected_pid and os.waitstatus_to_exitcode(status) == 0,
                        "STATIC_WATCHDOG", "watchdog failed cleanup")
            except BaseException as exc:
                if error is None: error = exc
                if self.watchdog_pid is not None:
                    try: os.kill(self.watchdog_pid, signal.SIGKILL)
                    except ProcessLookupError: pass
                    try: os.waitpid(self.watchdog_pid, 0)
                    except ChildProcessError: pass
            self.watchdog_pid = None
        if self.watch_report is not None: os.close(self.watch_report); self.watch_report = None
        try:
            if self.domain is not None: self.domain.close()
            if self.root is not None: self._remove_root()
        except BaseException as exc:
            if error is None: error = exc
        finally:
            for fd in (self.uid_lock, self.parent_fd):
                if fd is not None: os.close(fd)
            self.uid_lock = self.parent_fd = None; self.closed = True
        if error is not None: raise error

    def _remove_root(self):
        os.rmdir(self.root.name, dir_fd=self.parent_fd)

    def __enter__(self): return self
    def __exit__(self, *_): self.close()
