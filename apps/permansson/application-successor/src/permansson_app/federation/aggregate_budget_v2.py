"""Exact aggregate accounting for a single receiver-owned run.

This module is a ledger, not a process-containment backend. CPU is cumulative
cpu.stat usage_usec, not cpu.max bandwidth. Failed attempts retain all charges.
No report from this module claims kernel enforcement or authorizes execution.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, fields
import re
import secrets

from ..errors import AppError

_ROLES = ("producer", "provider", "native_verifier", "independent_checker", "finalize")
_COUNTER = re.compile(r"(?:0|[1-9][0-9]{0,19})\Z")


def require(ok, code, message):
    if not ok:
        raise AppError(code, message)


def natural(value, name):
    require(type(value) is int and 0 <= value <= 2**64 - 1,
            "AGGREGATE_COUNTER", name + " must be a bounded nonnegative integer")
    return value


def kernel_fields(raw: str, *, required: tuple[str, ...]) -> dict[str, int]:
    """Parse a bounded kernel key/value counter file without duplicate collapse."""
    require(type(raw) is str and len(raw) <= 8192,
            "AGGREGATE_COUNTER", "counter file exceeds supported bound")
    out = {}
    for line in raw.splitlines():
        fields = line.split()
        require(len(fields) == 2 and fields[0] not in out and
                re.fullmatch(r"[a-z_]+", fields[0]) is not None and
                _COUNTER.fullmatch(fields[1]) is not None,
                "AGGREGATE_COUNTER", "malformed or duplicate kernel counter")
        out[fields[0]] = natural(int(fields[1]), fields[0])
    require(set(required) <= set(out), "AGGREGATE_COUNTER", "missing kernel counter")
    return out


@dataclass(frozen=True)
class AggregateLimits:
    cpu_us: int = 240_000_000
    wall_ns: int = 300_000_000_000
    memory_bytes: int = 2 * 1024**3
    output_bytes: int = 32 * 1024**2
    pids: int = 32
    work_units: int = 5_000_000
    attempts: int = 16

    def __post_init__(self):
        caps = {
            "cpu_us": 240_000_000, "wall_ns": 300_000_000_000,
            "memory_bytes": 2 * 1024**3, "output_bytes": 32 * 1024**2,
            "pids": 32, "work_units": 5_000_000, "attempts": 16,
        }
        for field in fields(self):
            value = getattr(self, field.name)
            require(type(value) is int and 1 <= value <= caps[field.name],
                    "AGGREGATE_LIMITS", "limits may only lower " + field.name)

    @classmethod
    def parse(cls, values: object):
        names = {field.name for field in fields(cls)}
        require(type(values) is dict and set(values) <= names,
                "AGGREGATE_LIMITS", "unknown aggregate budget field")
        return cls(**values)


@dataclass(frozen=True)
class KernelObservation:
    run_id: str
    cgroup_identity: tuple[int, int]
    monotonic_ns: int
    cpu_us: int
    memory_peak_bytes: int
    pids_current: int
    populated: bool
    memory_max_events: int = 0
    oom_events: int = 0
    oom_kill_events: int = 0
    pids_max_events: int = 0

    def __post_init__(self):
        require(type(self.run_id) is str and
                re.fullmatch(r"[0-9a-f]{32}", self.run_id) is not None,
                "AGGREGATE_ID", "invalid run identity")
        require(type(self.cgroup_identity) is tuple and len(self.cgroup_identity) == 2,
                "AGGREGATE_ID", "device/inode identity required")
        for value in self.cgroup_identity:
            natural(value, "cgroup identity")
        for field in fields(self):
            if field.name not in ("run_id", "cgroup_identity", "populated"):
                natural(getattr(self, field.name), field.name)
        require(type(self.populated) is bool,
                "AGGREGATE_COUNTER", "populated must be a Boolean")
        # Zombies can remain charged to pids.current after populated becomes false.
        # Final cleanup still requires no live tasks AND released PID charges.


class AggregateLedger:
    """One budget across all stages, retries, captured outputs and receiver work.

    Callers are trusted supervisor code. Observations must come from the same
    sealed cgroup object. Their consistency cannot establish that the object
    was sealed, the counters authentic, or descendants unable to escape.
    """
    def __init__(self, limits: AggregateLimits, initial: KernelObservation):
        require(type(limits) is AggregateLimits and type(initial) is KernelObservation,
                "AGGREGATE_INPUT", "typed limits and initial observation required")
        require(not initial.populated and initial.pids_current == 0 and
                all(getattr(initial, field) == 0 for field in
                    ("cpu_us", "memory_peak_bytes", "memory_max_events",
                     "oom_events", "oom_kill_events", "pids_max_events")),
                "AGGREGATE_INITIAL", "fresh empty counter domain required")
        self.limits = limits
        self.run_id = initial.run_id
        self.cgroup_identity = initial.cgroup_identity
        self._initial_ns = initial.monotonic_ns
        self._last = initial
        self._output = 0
        self._work = 0
        self._peak_pids = 0
        self._attempts = []
        self._active = None
        self._next_role = 0
        self._terminal = None
        self._trusted_cpu_us = 0
        self._trusted_memory_peak = 0
        self._trusted_monotonic_ns = initial.monotonic_ns

    @staticmethod
    def new_run_id():
        return secrets.token_hex(16)

    def _open(self):
        require(self._terminal is None, "AGGREGATE_TERMINAL", "aggregate run is terminal")

    def _exhaust(self, reason):
        self._terminal = "BUDGET_EXHAUSTED"
        if self._active is not None:
            self._active["status"] = "BUDGET_EXHAUSTED"
        raise AppError("AGGREGATE_EXHAUSTED", reason)

    def begin_attempt(self, role: str):
        self._open()
        require(self._active is None and self._next_role < len(_ROLES) and
                role == _ROLES[self._next_role],
                "AGGREGATE_STAGE", "unexpected stage or nested budget attempt")
        if len(self._attempts) >= self.limits.attempts:
            self._exhaust("aggregate attempt budget exhausted")
        attempt = {"number": len(self._attempts) + 1, "role": role,
                   "cpu_start_us": self._last.cpu_us,
                   "output_start_bytes": self._output, "status": "RUNNING"}
        self._attempts.append(attempt)
        self._active = attempt
        return attempt["number"]

    def observe(self, sample: KernelObservation):
        self._open()
        require(type(sample) is KernelObservation and
                sample.run_id == self.run_id and
                sample.cgroup_identity == self.cgroup_identity,
                "AGGREGATE_ID", "observation belongs to another run or cgroup")
        monotone = ("monotonic_ns", "cpu_us", "memory_peak_bytes",
                    "memory_max_events", "oom_events", "oom_kill_events", "pids_max_events")
        require(all(getattr(sample, key) >= getattr(self._last, key) for key in monotone),
                "AGGREGATE_RESET", "cumulative kernel counters moved backwards")
        self._last = sample
        self._peak_pids = max(self._peak_pids, sample.pids_current)
        if sample.cpu_us + self._trusted_cpu_us > self.limits.cpu_us:
            self._exhaust("aggregate cumulative CPU budget exhausted")
        if sample.monotonic_ns - self._initial_ns > self.limits.wall_ns:
            self._exhaust("aggregate wall budget exhausted")
        if sample.memory_peak_bytes + self._trusted_memory_peak > self.limits.memory_bytes:
            self._exhaust("aggregate peak memory budget exhausted")
        if sample.pids_current > self.limits.pids:
            self._exhaust("aggregate task budget exhausted")
        if any(getattr(sample, field) for field in
               ("memory_max_events", "oom_events", "oom_kill_events", "pids_max_events")):
            self._exhaust("kernel resource exhaustion event observed")

    def charge_output(self, size: int):
        self._open()
        natural(size, "output byte charge")
        self._output += size
        if self._output > self.limits.output_bytes:
            self._exhaust("combined outputs across attempts exceed budget")

    def charge_work(self, units: int):
        self._open()
        natural(units, "receiver work charge")
        self._work += units
        if self._work > self.limits.work_units:
            self._exhaust("aggregate receiver work budget exhausted")

    def observe_trusted_overhead(self, *, cpu_us: int, memory_peak_bytes: int,
                                 monotonic_ns: int | None = None):
        """Include a host controller's cumulative CPU and conservative peak RSS.

        These remain observations, distinct from kernel domain counters. The
        whole-pipeline candidate puts its coordinator and watchdog *inside* the
        parent cgroup; only the fixed host-side reader is charged here. Adding
        the two peaks is conservative even when their maxima occur separately.
        """
        self._open()
        natural(cpu_us, "trusted receiver CPU")
        natural(memory_peak_bytes, "trusted receiver peak memory")
        monotonic_ns = self._last.monotonic_ns if monotonic_ns is None else natural(monotonic_ns, "trusted receiver time")
        require(cpu_us >= self._trusted_cpu_us and memory_peak_bytes >= self._trusted_memory_peak,
                "AGGREGATE_RESET", "trusted receiver overhead moved backwards")
        require(monotonic_ns >= self._trusted_monotonic_ns,
                "AGGREGATE_RESET", "trusted receiver clock moved backwards")
        self._trusted_cpu_us, self._trusted_memory_peak = cpu_us, memory_peak_bytes
        self._trusted_monotonic_ns = monotonic_ns
        if self._last.cpu_us + cpu_us > self.limits.cpu_us:
            self._exhaust("whole-run CPU including trusted receiver exhausted")
        if self._last.memory_peak_bytes + memory_peak_bytes > self.limits.memory_bytes:
            self._exhaust("whole-run memory including trusted receiver exhausted")
        if monotonic_ns - self._initial_ns > self.limits.wall_ns:
            self._exhaust("whole-run wall budget including trusted finalization exhausted")

    def finish_attempt(self, *, exit_code: int, independent_check_passed: bool):
        self._open()
        require(self._active is not None and type(exit_code) is int and
                -255 <= exit_code <= 255 and type(independent_check_passed) is bool,
                "AGGREGATE_ATTEMPT", "active attempt and literal outcome required")
        require(not self._last.populated and self._last.pids_current == 0,
                "AGGREGATE_DESCENDANTS", "attempt still has live descendants")
        accepted = exit_code == 0 and independent_check_passed
        self._active.update(
            status="OBSERVED_PASS" if accepted else "EXECUTION_FAILURE",
            exit_code=exit_code,
            independent_check_passed=independent_check_passed,
            cpu_end_us=self._last.cpu_us, output_end_bytes=self._output,
        )
        self._active = None
        if accepted:
            self._next_role += 1
        return accepted

    def cancel(self):
        self._open()
        self._terminal = "CANCELLED_CLEANUP_UNVERIFIED"
        if self._active is not None:
            self._active["status"] = "CANCELLED_CLEANUP_UNVERIFIED"

    def snapshot(self):
        return {
            "format": "Permansson.App.AggregateAccounting.v2",
            "run_id": self.run_id, "cgroup_identity": list(self.cgroup_identity),
            "limits": asdict(self.limits),
            "status": self._terminal or "IN_PROGRESS",
            "cpu_us": self._last.cpu_us,
            "wall_ns": max(self._last.monotonic_ns, self._trusted_monotonic_ns) - self._initial_ns,
            "memory_peak_bytes": self._last.memory_peak_bytes,
            "pids_peak_observed": self._peak_pids,
            "output_bytes": self._output, "receiver_work_units": self._work,
            "attempts": [dict(row) for row in self._attempts],
            "scope": "OBSERVATION_ACCOUNTING_ONLY",
            "kernel_enforcement_verified": False,
            "descendant_cleanup_verified": False,
            "release_authorized": False,
            "trusted_receiver_cpu_us": self._trusted_cpu_us,
            "trusted_receiver_memory_peak_bytes": self._trusted_memory_peak,
            "total_cpu_us": self._last.cpu_us + self._trusted_cpu_us,
            "conservative_total_memory_peak_bytes": self._last.memory_peak_bytes + self._trusted_memory_peak,
        }

    def seal_observations(self):
        self._open()
        require(self._active is None and self._next_role == len(_ROLES),
                "AGGREGATE_INCOMPLETE", "not all registered stages passed")
        require(not self._last.populated and self._last.pids_current == 0,
                "AGGREGATE_DESCENDANTS", "observed descendants remain")
        self._terminal = "OBSERVATIONS_COMPLETE_NOT_ENFORCEMENT"
        return self.snapshot()
