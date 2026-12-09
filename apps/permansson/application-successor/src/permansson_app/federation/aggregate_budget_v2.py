"""One cumulative budget for a selected multi-process candidate (I05).

Counters are supplied by a receiver-owned observer of a fresh dedicated group.
This is the accounting/acceptance layer, not a Linux sandbox. A CPU rate cap,
RLIMIT_CPU on individual workers, or a supplied JSON record cannot qualify a
process tree. An over-limit or failed attempt irreversibly rejects the session.
"""
from __future__ import annotations

from dataclasses import dataclass, fields
from ..errors import AppError

STAGES = ("parse", "produce", "verify", "check", "finalize")
MAX_COUNTER = (1 << 63) - 1


def require(ok, message, code="AGGREGATE_BUDGET_V2"):
    if not ok:
        raise AppError(code, message)


def bounded_int(value, cap=MAX_COUNTER):
    require(type(value) is int and 0 <= value <= cap, "counter outside bounded integer domain")
    return value


@dataclass(frozen=True)
class AggregateLimits:
    # These are candidate ceilings, not an activation of the old application.
    wall_ns: int = 300_000_000_000
    cpu_us: int = 240_000_000
    memory_bytes: int = 2 * 1024**3
    tasks: int = 16
    output_bytes: int = 32 * 1024**2
    stream_bytes: int = 1024**2
    work_units: int = 10_000_000

    def __post_init__(self):
        for f in fields(self):
            value = getattr(self, f.name)
            require(type(value) is int and 0 < value <= f.default, "candidate limit outside fixed ceiling: " + f.name)
        require(self.stream_bytes <= self.output_bytes, "stream cap exceeds total output cap")

    def record(self):
        return {f.name:getattr(self,f.name) for f in fields(self)}


@dataclass(frozen=True)
class KernelSample:
    group: str
    monotonic_ns: int
    cpu_us: int
    peak_memory: int
    peak_tasks: int
    current_tasks: int
    populated: bool
    memory_max_events: int
    oom_events: int
    oom_kills: int
    pids_max_events: int

    def __post_init__(self):
        require(type(self.group) is str and 0 < len(self.group) <= 256, "invalid group identity")
        for f in fields(self):
            if f.name not in ("group","populated"):
                bounded_int(getattr(self,f.name))
        require(type(self.populated) is bool and self.current_tasks <= self.peak_tasks, "inconsistent task sample")


class AggregateLedger:
    """Monotonic session state. No retry or nested stage resets the outer budget.

    A caller must charge every emitted byte before writing it and account for
    failed attempts. A future admitted backend must enforce the same limits on
    filesystem writes and descendants, independently of this Python ledger.
    """
    def __init__(self, limits: AggregateLimits, initial: KernelSample, *, stages=STAGES):
        require(type(limits) is AggregateLimits and type(initial) is KernelSample, "typed budget and sample required")
        require(tuple(stages) == STAGES, "unsupported or incomplete stage inventory")
        require(not initial.populated and initial.current_tasks == initial.peak_tasks == initial.cpu_us == 0 and
                not any((initial.memory_max_events,initial.oom_events,initial.oom_kills,initial.pids_max_events)),
                "budget requires a fresh, empty group, not a reused baseline")
        self._limits, self._initial, self._last = limits, initial, initial
        self._stages = STAGES
        self._index = 0
        self._active = None
        self._failure = None
        self._complete = False
        self._output = self._stream = self._work = 0
        self._results = []
        self._check_limits(initial)

    @property
    def failure(self):
        return self._failure

    def _reject(self, message, code="AGGREGATE_BUDGET_V2"):
        if self._failure is None:
            self._failure = message
        raise AppError(code, self._failure)

    def _live(self):
        if self._failure is not None:
            self._reject(self._failure)
        if self._complete:
            self._reject("session is already finalized")

    def _check_limits(self, sample):
        l = self._limits
        for actual, cap, code in ((sample.monotonic_ns-self._initial.monotonic_ns,l.wall_ns,"BUDGET_TIMEOUT"),
                                  (sample.cpu_us,l.cpu_us,"BUDGET_CPU"),
                                  (sample.peak_memory,l.memory_bytes,"BUDGET_MEMORY"),
                                  (sample.peak_tasks,l.tasks,"BUDGET_TASKS"),
                                  (self._output,l.output_bytes,"BUDGET_OUTPUT"),
                                  (self._stream,l.stream_bytes,"BUDGET_STREAM"),
                                  (self._work,l.work_units,"BUDGET_WORK")):
            if actual > cap:
                self._reject("aggregate limit exceeded: " + code,code)
        if sample.oom_events or sample.oom_kills or sample.memory_max_events:
            self._reject("kernel memory boundary hit", "BUDGET_MEMORY")
        if sample.pids_max_events:
            self._reject("kernel task boundary hit", "BUDGET_TASKS")

    def observe(self, sample):
        self._live()
        if type(sample) is not KernelSample or sample.group != self._initial.group:
            self._reject("group identity changed or reset")
        previous = self._last
        monotonic = ("monotonic_ns","cpu_us","peak_memory","peak_tasks","memory_max_events","oom_events","oom_kills","pids_max_events")
        if sample.monotonic_ns <= previous.monotonic_ns or any(getattr(sample,k)<getattr(previous,k) for k in monotonic):
            self._reject("nonmonotonic counters or observation clock")
        self._last = sample
        self._check_limits(sample)

    def begin(self, name):
        self._live()
        if self._active is not None or self._index >= len(self._stages) or name != self._stages[self._index]:
            self._reject("nested, repeated or out-of-order stage")
        self._active = name

    def charge(self, *, emitted_bytes=0, stream_bytes=0, work_units=0):
        self._live()
        if self._active is None:
            self._reject("charge outside selected stage")
        try:
            for v in (emitted_bytes,stream_bytes,work_units):
                bounded_int(v)
        except AppError:
            self._reject("invalid charge")
        # Stream bytes are counted once in total, separately in stream cap.
        self._output += emitted_bytes + stream_bytes
        self._stream += stream_bytes
        self._work += work_units
        self._check_limits(self._last)

    def end(self, name, sample, *, exit_code):
        self._live()
        if self._active is None or self._active != name or type(exit_code) is not int:
            self._reject("unbound stage completion")
        self.observe(sample)
        if exit_code != 0:
            self._reject("provider or checker failed; no mathematical result", "PROVIDER_FAILED")
        if sample.populated or sample.current_tasks:
            self._reject("descendant still running at stage completion", "BUDGET_DESCENDANT")
        self._results.append({"stage":name,"exit_code":exit_code,"cumulative_cpu_us":sample.cpu_us,
                              "cumulative_output_bytes":self._output,"cumulative_work_units":self._work})
        self._active = None
        self._index += 1

    def cancel(self):
        self._reject("session cancelled; descendant cleanup still requires kernel observation", "BUDGET_CANCELLED")

    def finish(self, sample):
        self._live()
        if self._active is not None or self._index != len(self._stages):
            self._reject("missing stage completion")
        self.observe(sample)
        if sample.populated or sample.current_tasks:
            self._reject("descendant survives final observation", "BUDGET_DESCENDANT")
        self._complete = True
        return {"format":"Permansson.App.AggregateBudgetObservation.v2","status":"OBSERVED_COUNTERS_WITHIN_LIMITS_NOT_ADMITTED",
                "group":sample.group,"limits":self._limits.record(),"stages":[dict(r) for r in self._results],
                "wall_ns":sample.monotonic_ns-self._initial.monotonic_ns,"cpu_us":sample.cpu_us,
                "peak_memory_bytes":sample.peak_memory,"peak_tasks":sample.peak_tasks,
                "output_bytes":self._output,"stream_bytes":self._stream,"work_units":self._work,
                "kernel_containment_qualified":False,"strict_cumulative_cpu_enforced":False,
                "resource_admitted":False,"permission_to_execute":False,"release_authorized":False}
