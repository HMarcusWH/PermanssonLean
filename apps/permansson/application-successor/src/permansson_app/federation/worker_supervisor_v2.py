"""Receiver-owned executable preparation and fail-closed external execution.

The exact aggregate ledger is implemented separately. This module deliberately
admits no process-tree executor until a privilege-separated backend completes
real kernel qualification. There is no sampled/per-process fallback and no
request field that can authorize an arbitrary executable or workflow.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import ctypes
import os
from pathlib import Path
import platform
import re
import stat
import time

from ..errors import AppError
from .aggregate_budget_v2 import (
    AggregateLedger, AggregateLimits, KernelObservation, kernel_fields, natural, require,
)
from .platform_contract_v2 import inspect_platform, require_aggregate_backend

MAX_EXECUTABLE_BYTES = 128 * 1024**2
MAX_REQUEST_BYTES = 512 * 1024


@dataclass(frozen=True)
class ReceiverProgram:
    """An expected identity supplied by trusted receiver provisioning code.

    This data type does not itself admit or execute the program. Runtime assets,
    dynamic libraries and scripts would need their own frozen closure before
    an external backend could be registered.
    """
    identifier: str
    path: Path
    sha256: str
    owner_uid: int = 0

    def __post_init__(self):
        require(type(self.identifier) is str and
                re.fullmatch(r"[a-z0-9][a-z0-9_.-]{0,95}", self.identifier) is not None,
                "PROVIDER_IDENTITY", "invalid preprovisioned program identifier")
        require(type(self.path) is type(Path()) and self.path.is_absolute(),
                "PROVIDER_IDENTITY", "absolute receiver-owned executable path required")
        require(type(self.sha256) is str and
                re.fullmatch(r"[0-9a-f]{64}", self.sha256) is not None,
                "PROVIDER_IDENTITY", "expected executable SHA-256 required")
        require(type(self.owner_uid) is int and self.owner_uid >= 0,
                "PROVIDER_IDENTITY", "expected owner UID required")


def verify_preprovisioned_program(program: ReceiverProgram) -> dict:
    """Read/hash an existing ordinary ELF file; never fetch, build or execute it."""
    require(type(program) is ReceiverProgram,
            "PROVIDER_IDENTITY", "receiver-owned program identity required")
    require(os.name == "posix" and hasattr(os, "O_NOFOLLOW"),
            "PLATFORM_UNQUALIFIED", "no-follow file identity checks unavailable")
    path = program.path
    try:
        for parent in (path.parent, *path.parent.parents):
            info = os.lstat(parent)
            require(stat.S_ISDIR(info.st_mode) and not stat.S_ISLNK(info.st_mode) and
                    info.st_uid == program.owner_uid and not info.st_mode & 0o022,
                    "PROVIDER_IDENTITY", "executable ancestry is not sealed to expected owner")
        fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
    except OSError as exc:
        raise AppError("PROVIDER_IDENTITY", "cannot open immutable preprovisioned executable") from exc
    try:
        before = os.fstat(fd)
        require(stat.S_ISREG(before.st_mode) and before.st_uid == program.owner_uid and
                not before.st_mode & 0o022 and before.st_mode & 0o111 and
                4 <= before.st_size <= MAX_EXECUTABLE_BYTES,
                "PROVIDER_IDENTITY", "invalid executable mode, owner or byte size")
        h, prefix, total = sha256(), b"", 0
        while True:
            block = os.read(fd, min(131072, MAX_EXECUTABLE_BYTES - total + 1))
            if not block:
                break
            total += len(block)
            require(total <= MAX_EXECUTABLE_BYTES,
                    "PROVIDER_IDENTITY", "executable grew beyond supported budget")
            if not prefix:
                prefix = block[:4]
            h.update(block)
        after = os.fstat(fd)
        require(prefix == b"\x7fELF", "PROVIDER_IDENTITY", "only explicit ELF images supported")
        require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
                (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns) and
                total == before.st_size and h.hexdigest() == program.sha256,
                "PROVIDER_IDENTITY", "executable identity changed or digest differs")
        return {
            "identifier": program.identifier, "path": str(path),
            "sha256": h.hexdigest(), "bytes": total, "owner_uid": program.owner_uid,
            "device": before.st_dev, "inode": before.st_ino,
            "status": "IDENTITY_CHECKED_NOT_EXECUTION_ADMITTED",
            "dependency_closure_checked": False,
            "aggregate_enforcement_qualified": False,
        }
    finally:
        os.close(fd)


def execution_failure(exit_code: int, reason: str) -> dict:
    require(type(exit_code) is int and -255 <= exit_code <= 255 and
            type(reason) is str and 0 < len(reason) <= 512,
            "PROVIDER_EXECUTION", "bounded literal failure outcome required")
    return {
        "status": "EXECUTION_FAILURE", "exit_code": exit_code, "reason": reason,
        "mathematical_result": None, "certificate_accepted": False,
        "infeasible": None, "release_authorized": False,
    }


def execute_registered_pipeline(profile_id: str, request: bytes,
                                limits: AggregateLimits | None = None, *, provision=None,
                                cancellation_fd=None):
    """Refuse execution before opening a provider, spawning, or writing output.

    Registration of a real backend is intentionally a source change. Neither
    a matching executable hash nor an observation-only ledger can switch this
    unsupported route into an admitted capability.
    """
    require(type(profile_id) is str and
            re.fullmatch(r"[a-z0-9][a-z0-9_.-]{0,95}", profile_id) is not None,
            "PROVIDER_PROFILE", "bounded receiver profile identifier required")
    require(type(request) is bytes and len(request) <= MAX_REQUEST_BYTES,
            "PROVIDER_INPUT", "bounded input bytes required")
    require(limits is None or type(limits) is AggregateLimits,
            "AGGREGATE_LIMITS", "typed aggregate limits required")
    require_aggregate_backend()
    # This executable continuation is intentionally behind the source-owned
    # admission gate. Local qualification uses the separate explicit candidate
    # API; no request-controlled flag can skip the gate.
    from .registered_pipeline_v2 import observe_registered_pipeline
    return observe_registered_pipeline(profile_id, request, provision, limits, cancellation_fd)


def platform_status() -> dict:
    return inspect_platform()


class CgroupBudgetDomain:
    """Real cgroup-v2 resource domain for trusted, privileged provisioning.

    This candidate implements kernel memory/task limits, cumulative accounting,
    whole-cgroup cancellation, and identity-bound cleanup. It is intentionally
    NOT a provider launcher or an admitted backend: private runtime filesystem,
    worker privilege separation, supervisor-death watchdog and the shared
    output boundary must be qualified together by a separate supervisor.

    An ordinary directory containing similarly named counter files is rejected
    using fstatfs, before any directory or file is created. No mock filesystem
    may be selected by a production request. The caller must be UID 0 and must
    supply a pre-delegated, root-owned cgroup with cpu/memory/pids enabled.
    """

    _CGROUP2_SUPER_MAGIC = 0x63677270
    _CONTROLLERS = frozenset({"cpu", "memory", "pids"})
    _SETTING_NAMES = ("memory.max", "memory.swap.max", "memory.oom.group", "pids.max", "cpu.max")

    def __init__(self, delegation: Path, limits: AggregateLimits):
        require(type(limits) is AggregateLimits, "AGGREGATE_LIMITS", "typed receiver limits required")
        require(platform.system() == "Linux" and platform.machine() == "x86_64"
                and hasattr(os, "geteuid") and os.geteuid() == 0,
                "PLATFORM_UNQUALIFIED", "candidate kernel provisioning needs Linux x86_64 and UID 0")
        self.limits, self.run_id = limits, AggregateLedger.new_run_id()
        self.path = Path(delegation).absolute()
        require(self.path == self.path.resolve(), "AGGREGATE_DOMAIN", "linked delegation path")
        self._parent_fd = self._fd = None
        self._name = "permansson-" + self.run_id
        self._identity = None
        self._closed = False
        self._owned_child_reaper = None
        try:
            self._parent_fd = self._open_sealed_directory(self.path)
            self._require_cgroup2(self._parent_fd)
            enabled = self._read_at(self._parent_fd, "cgroup.subtree_control").split()
            require(self._CONTROLLERS <= set(enabled), "PLATFORM_UNQUALIFIED",
                    "receiver must delegate cpu, memory and pids before provisioning")
            require(not self._read_at(self._parent_fd, "cgroup.procs").strip(),
                    "AGGREGATE_DOMAIN", "delegation contains processes; no internal tasks allowed")
            os.mkdir(self._name, 0o700, dir_fd=self._parent_fd)
            self._fd = os.open(self._name, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC | os.O_NOFOLLOW,
                               dir_fd=self._parent_fd)
            info = os.fstat(self._fd)
            self._identity = info.st_dev, info.st_ino
            self.path = self.path / self._name
            self._require_cgroup2(self._fd)
            settings = {
                "memory.max": str(limits.memory_bytes), "memory.swap.max": "0",
                "memory.oom.group": "1", "pids.max": str(limits.pids),
                # This throttles overshoot between cumulative CPU observations.
                # It is never interpreted as the total CPU budget.
                "cpu.max": "100000 100000",
            }
            for name, value in settings.items():
                self._write(name, value)
                require(self._read(name).strip() == value, "AGGREGATE_DOMAIN",
                        "kernel did not retain the selected " + name)
            self._settings = settings
            self.initial = self.observe()
            self.ledger = AggregateLedger(limits, self.initial)
        except BaseException:
            self._cleanup_unstarted()
            raise

    @staticmethod
    def _open_sealed_directory(path):
        """Walk every component through no-follow directory descriptors."""
        fd = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
        try:
            for component in path.parts[1:]:
                next_fd = os.open(component, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC | os.O_NOFOLLOW,
                                  dir_fd=fd)
                os.close(fd)
                fd = next_fd
                info = os.fstat(fd)
                require(stat.S_ISDIR(info.st_mode) and info.st_uid == 0
                        and not info.st_mode & 0o022, "AGGREGATE_DOMAIN",
                        "delegation ancestry is writable by another identity")
            return fd
        except BaseException:
            os.close(fd)
            raise

    @classmethod
    def _require_cgroup2(cls, fd):
        # A generously sized aligned buffer avoids dependence on struct statfs
        # tail fields. On the selected x86_64 ABI f_type is its first long.
        libc = ctypes.CDLL(None, use_errno=True)
        libc.fstatfs.argtypes = [ctypes.c_int, ctypes.c_void_p]
        libc.fstatfs.restype = ctypes.c_int
        buffer = (ctypes.c_long * 32)()
        require(libc.fstatfs(fd, ctypes.byref(buffer)) == 0
                and buffer[0] == cls._CGROUP2_SUPER_MAGIC,
                "PLATFORM_UNQUALIFIED", "delegation is not an actual cgroup-v2 filesystem")

    @staticmethod
    def _read_at(directory, name):
        fd = os.open(name, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW, dir_fd=directory)
        try:
            value = os.read(fd, 8193)
            require(len(value) <= 8192, "AGGREGATE_COUNTER", "kernel interface exceeds byte budget")
            return value.decode("ascii")
        except UnicodeError as exc:
            raise AppError("AGGREGATE_COUNTER", "non-ASCII kernel interface") from exc
        finally:
            os.close(fd)

    def _check_identity(self):
        require(not self._closed and self._fd is not None, "AGGREGATE_DOMAIN", "closed kernel domain")
        info = os.fstat(self._fd)
        current = os.stat(self._name, dir_fd=self._parent_fd, follow_symlinks=False)
        require((info.st_dev, info.st_ino) == self._identity == (current.st_dev, current.st_ino)
                and stat.S_ISDIR(current.st_mode) and current.st_uid == 0
                and not current.st_mode & 0o077,
                "AGGREGATE_DOMAIN", "kernel accounting domain was replaced or unsealed")

    def _read(self, name):
        self._check_identity()
        return self._read_at(self._fd, name)

    def _write(self, name, value):
        self._check_identity()
        fd = os.open(name, os.O_WRONLY | os.O_CLOEXEC | os.O_NOFOLLOW, dir_fd=self._fd)
        try:
            raw = (value + "\n").encode("ascii")
            require(os.write(fd, raw) == len(raw), "AGGREGATE_DOMAIN", "incomplete kernel control write")
        finally:
            os.close(fd)

    def observe(self):
        """Read authentic cumulative counters from this retained directory FD."""
        cpu = kernel_fields(self._read("cpu.stat"), required=("usage_usec",))
        memory = kernel_fields(self._read("memory.events"), required=("max", "oom", "oom_kill"))
        pids = kernel_fields(self._read("pids.events"), required=("max",))
        events = kernel_fields(self._read("cgroup.events"), required=("populated",))
        require(events["populated"] in (0, 1), "AGGREGATE_COUNTER", "invalid populated counter")
        def scalar(name):
            text = self._read(name).strip()
            require(re.fullmatch(r"(?:0|[1-9][0-9]{0,19})", text) is not None,
                    "AGGREGATE_COUNTER", "malformed scalar counter")
            return natural(int(text), name)
        return KernelObservation(self.run_id, self._identity, time.monotonic_ns(), cpu["usage_usec"],
                                 scalar("memory.peak"), scalar("pids.current"), bool(events["populated"]),
                                 memory["max"], memory["oom"], memory["oom_kill"], pids["max"])

    def sample(self):
        """Charge the shared ledger; any exhaustion kills the entire domain."""
        try:
            for name, expected in self._settings.items():
                require(self._read(name).strip() == expected, "AGGREGATE_DOMAIN", "kernel limit changed")
            sample = self.observe()
            self.ledger.observe(sample)
        except BaseException:
            self.kill_and_wait()
            raise
        return sample

    def attach_stopped_child(self, pid):
        """Attach an already stopped trusted launcher before untrusted execution.

        This must not be used to admit an arbitrary provider process. The
        separate launcher still has to seal its filesystem, remove privileges,
        close inherited descriptors and install its execution policy.
        """
        require(type(pid) is int and 1 < pid < 2**31, "AGGREGATE_DOMAIN", "invalid launcher PID")
        with Path(f"/proc/{pid}/status").open("r", encoding="ascii") as stream:
            text = stream.read(16385)
        require(len(text) <= 16384, "AGGREGATE_DOMAIN", "unexpected launcher status size")
        fields = dict(line.split(":", 1) for line in text.splitlines() if ":" in line)
        require(fields.get("PPid", "").strip() == str(os.getpid())
                and fields.get("State", "").lstrip().startswith("T ")
                and fields.get("Uid", "").split() == ["0"] * 4,
                "AGGREGATE_DOMAIN", "launcher must be this process's stopped privileged child")
        self._write("cgroup.procs", str(pid))
        require(str(pid) in self._read("cgroup.procs").split(), "AGGREGATE_DOMAIN",
                "kernel did not attach the launcher")
        return self.sample()

    def set_owned_child_reaper(self, callback):
        """Install trusted nonblocking reaping of explicitly known owned children.

        Never use waitpid(-1) or consume watchdog/unrelated statuses. This is
        receiver setup, not a request-supplied cleanup adapter.
        """
        require(callback is None or callable(callback), "AGGREGATE_DOMAIN", "invalid owned-child reaper")
        self._owned_child_reaper = callback

    def kill_and_wait(self, *, timeout_seconds=5):
        """Use cgroup.kill, including descendants which changed process groups."""
        require(type(timeout_seconds) in (int, float) and not isinstance(timeout_seconds, bool)
                and 0 < timeout_seconds <= 5, "AGGREGATE_DOMAIN", "bounded cleanup timeout required")
        self._write("cgroup.kill", "1")
        deadline = time.monotonic() + timeout_seconds
        while True:
            if self._owned_child_reaper is not None:
                self._owned_child_reaper()
            observation = self.observe()
            if not observation.populated and observation.pids_current == 0:
                return {"status": "KERNEL_DOMAIN_OBSERVED_EMPTY", "run_id": self.run_id,
                        "cgroup_identity": list(self._identity), "aggregate_enforcement_qualified": False,
                        "supervisor_death_cleanup_qualified": False}
            require(time.monotonic() < deadline, "AGGREGATE_CLEANUP", "descendants remain after cgroup.kill")
            time.sleep(0.01)

    def _cleanup_unstarted(self):
        if self._fd is not None:
            os.close(self._fd)
            self._fd = None
        if self._parent_fd is not None:
            try:
                os.rmdir(self._name, dir_fd=self._parent_fd)
            except FileNotFoundError:
                pass
            finally:
                os.close(self._parent_fd)
                self._parent_fd = None
        self._closed = True

    def close(self):
        if self._closed:
            return
        self.kill_and_wait()
        self._cleanup_unstarted()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()
