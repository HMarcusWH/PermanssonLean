"""One enclosing cgroup for trusted computation and every provider descendant.

The host controller forks a stopped receiver into a separate control leaf.
That receiver creates all worker domains below the enclosing domain. A second
guard in its own leaf monitors the enclosing domain, including the receiver
and both guards; killing the receiver/host controller closes the lifetime pipe.
The host's fixed reader CPU and conservative peak RSS are additionally charged.

This is executable qualification code. Real kernel controls and independent
backend admission are still required; an accounting result grants neither.
"""
from __future__ import annotations

from hashlib import sha256
from dataclasses import asdict
import json
import os
from pathlib import Path
import resource
import select
import signal
import tempfile
import time

from ..errors import AppError
from .aggregate_budget_v2 import AggregateLimits, require
from .worker_supervisor_v2 import CgroupBudgetDomain
from .static_supervisor_candidate_v2 import _arm_parent_death, _prctl, _close_except


def _wait_stopped(pid, statuses):
    end = time.monotonic() + 5
    while True:
        got, status = os.waitpid(pid, os.WNOHANG | os.WUNTRACED)
        if got:
            if not os.WIFSTOPPED(status): statuses[pid] = status
            require(os.WIFSTOPPED(status) and os.WSTOPSIG(status) == signal.SIGSTOP,
                    "WHOLE_RUN_START", "trusted process failed before attachment")
            return
        require(time.monotonic() < end, "WHOLE_RUN_START", "stop handshake timed out")
        time.sleep(0.005)


def _kill_raw(directory):
    fd = os.open("cgroup.kill", os.O_WRONLY | os.O_CLOEXEC | os.O_NOFOLLOW, dir_fd=directory)
    try:
        require(os.write(fd, b"1\n") == 2, "WHOLE_RUN_GUARD", "incomplete enclosing kill")
    finally: os.close(fd)


def _require_guard_live(report, guard, statuses):
    # Any readability means an interruption marker or EOF, both failures until
    # the receiver deliberately closes the lifetime pipe during shutdown.
    require(guard not in statuses and not select.select([report], [], [], 0)[0],
            "WHOLE_RUN_GUARD", "enclosing guard was lost at receiver completion")


def _guard(directory, lifetime, report, limits, initial_ns, parent_pid):
    try:
        _arm_parent_death(parent_pid)
        _close_except({directory, lifetime, report})
        os.kill(os.getpid(), signal.SIGSTOP)
        # This guard is now included in the enclosing domain. It must survive
        # host death long enough to issue cgroup.kill, which also kills itself.
        _prctl(1, 0)
        if os.getppid() != parent_pid: _kill_raw(directory)
        os.write(report, b"R")
        while True:
            if select.select([lifetime], [], [], 0.005)[0] and not os.read(lifetime, 1):
                try: os.write(report, b"K")
                finally: _kill_raw(directory)
                os._exit(125)  # A successful enclosing kill cannot reach this.
            cpu = dict(line.split() for line in CgroupBudgetDomain._read_at(directory, "cpu.stat").splitlines())
            memory = dict(line.split() for line in CgroupBudgetDomain._read_at(directory, "memory.events").splitlines())
            pids = dict(line.split() for line in CgroupBudgetDomain._read_at(directory, "pids.events").splitlines())
            if (time.monotonic_ns() - initial_ns > limits.wall_ns or int(cpu["usage_usec"]) > limits.cpu_us
                    or any(int(memory[key]) for key in ("max", "oom", "oom_kill")) or int(pids["max"]) > 0):
                try: os.write(report, b"X")
                finally: _kill_raw(directory)
                os._exit(125)
    except BaseException:
        try: os.write(report, b"F")
        except BaseException: pass
        try: _kill_raw(directory)
        except BaseException: pass
        os._exit(125)


def _finish_receiver_result(result, ledger, start_cpu, receiver_decode=None, publication=None,
                            cancellation_fd=None):
    """Complete fixed host decoding and accounting before the visible commit.

    This is only the finalization of an already quiescent domain. The callback
    is receiver-owned source, never a request-selected deserializer or plugin.
    Its allocations and CPU remain charged even after domain removal. A decode
    error or exhausted budget cannot publish the retained wire result.
    """
    result_sha256 = sha256(result).hexdigest()
    def finish_host_accounting():
        ledger.observe_trusted_overhead(cpu_us=(time.process_time_ns() - start_cpu + 999) // 1000,
            memory_peak_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024,
            monotonic_ns=time.monotonic_ns())
        return ledger.snapshot()
    def require_not_cancelled():
        require(cancellation_fd is None or not select.select([cancellation_fd], [], [], 0)[0],
                "WHOLE_RUN_CANCELLED", "receiver cancelled before pipeline publication")
    snapshot = finish_host_accounting()
    snapshot.update(status="WHOLE_PIPELINE_OBSERVED_COMPLETE_REVIEW_REQUIRED",
        completion_scope="COUNTER_DOMAIN_QUIESCENT_NOT_STAGE_ACCEPTANCE_OR_BACKEND_ADMISSION",
        resource_scope="RECEIVER_GUARDS_WORKERS_AND_DESCENDANTS_IN_ONE_CGROUP",
        host_controller_overhead="OBSERVED_CPU_AND_CONSERVATIVE_PEAK_RSS_INCLUDED",
        cpu_cutoff="SAMPLED_CUMULATIVE_COUNTER_WITH_RATE_LIMIT_NOT_ZERO_OVERSHOOT",
        result_sha256=result_sha256, kernel_enforcement_verified=False,
        descendant_cleanup_verified=False)
    require_not_cancelled()
    try:
        decoded = result if receiver_decode is None else receiver_decode(result, snapshot)
    finally:
        # A failed decoder retains its consumed resources too. No successful
        # budget observation is inferred from the absence of a decoded result.
        current = finish_host_accounting()
        snapshot.update({key: current[key] for key in ("wall_ns", "trusted_receiver_cpu_us",
            "trusted_receiver_memory_peak_bytes", "total_cpu_us", "conservative_total_memory_peak_bytes")})
    require_not_cancelled()
    if publication is not None:
        publication = Path(publication).absolute()
        require(publication.parent == publication.parent.resolve() and not os.path.lexists(publication),
                "WHOLE_RUN_PUBLICATION", "fresh unlinked result directory required")
        parent_fd = CgroupBudgetDomain._open_sealed_directory(publication.parent)
        os.close(parent_fd)
        from ..proof.receiving_execution_v2 import _publish_directory
        with tempfile.TemporaryDirectory(dir=publication.parent, prefix=".pipeline-result-", ignore_cleanup_errors=True) as temporary:
            staged = Path(temporary) / "result"; staged.mkdir(mode=0o700)
            with (staged / "pipeline.json").open("xb") as stream:
                stream.write(result); stream.flush(); os.fsync(stream.fileno())
            current = finish_host_accounting()
            snapshot.update({key: current[key] for key in ("cpu_us", "wall_ns", "memory_peak_bytes",
                "trusted_receiver_cpu_us", "trusted_receiver_memory_peak_bytes", "total_cpu_us",
                "conservative_total_memory_peak_bytes")})
            # The child already charged all stage output plus this envelope.
            # All process cleanup and final budget checks succeeded before
            # this sole externally visible, no-replace commit operation.
            require_not_cancelled()
            _publish_directory(staged, publication)
    else:
        current = finish_host_accounting()
        snapshot.update({key: current[key] for key in ("wall_ns", "trusted_receiver_cpu_us",
            "trusted_receiver_memory_peak_bytes", "total_cpu_us", "conservative_total_memory_peak_bytes")})
        require_not_cancelled()
    return decoded, snapshot


def run_contained(operation, *, delegation: Path, limits: AggregateLimits, cancellation_fd=None,
                  publication: Path | None = None, receiver_decode=None):
    """Run fixed receiver code and return its checked host-side representation.

    ``operation`` is receiver source, never a request-selected callable. It
    receives the only permitted delegation for all nested provider stages.
    The optional fixed ``receiver_decode`` runs before final host accounting
    and publication. Exceptions, exhaustion or cancellation yield no result.
    """
    require(callable(operation) and type(limits) is AggregateLimits
            and (receiver_decode is None or callable(receiver_decode)),
            "WHOLE_RUN_INPUT", "trusted receiver operation and typed limits required")
    require(hasattr(os, "geteuid") and os.geteuid() == 0
            and len(os.listdir("/proc/self/task")) == 1,
            "PLATFORM_UNQUALIFIED", "single-threaded privileged receiver required before any fork")
    start_cpu = time.process_time_ns()
    outer = receiver_leaf = guard_leaf = ledger = None
    receiver = guard = None
    statuses = {}
    fds = set()
    closed = False
    def pipe():
        pair = os.pipe2(os.O_CLOEXEC); fds.update(pair); return pair
    def close(fd):
        if fd in fds: os.close(fd); fds.remove(fd)
    def reap():
        for pid in (receiver, guard):
            if pid is not None and pid not in statuses:
                try: got, status = os.waitpid(pid, os.WNOHANG)
                except ChildProcessError: continue
                if got: statuses[pid] = status
    try:
        outer = CgroupBudgetDomain(delegation, limits)
        outer._write("cgroup.subtree_control", "+cpu +memory +pids")
        require({"cpu", "memory", "pids"} <= set(outer._read("cgroup.subtree_control").split()),
                "WHOLE_RUN_DOMAIN", "enclosing domain lacks delegated controllers")
        receiver_leaf = CgroupBudgetDomain(outer.path, limits)
        guard_leaf = CgroupBudgetDomain(outer.path, limits)
        life_read, life_write = pipe(); report_read, report_write = pipe()
        parent = os.getpid()
        guard = os.fork()
        if guard == 0:
            _guard(outer._fd, life_read, report_write, limits, outer.initial.monotonic_ns, parent)
        _wait_stopped(guard, statuses); guard_leaf.attach_stopped_child(guard)
        os.kill(guard, signal.SIGCONT)
        close(life_read); close(report_write)
        require(bool(select.select([report_read], [], [], 5)[0]) and os.read(report_read, 1) == b"R",
                "WHOLE_RUN_GUARD", "enclosing guard did not become ready")
        out_read, out_write = pipe()
        receiver = os.fork()
        if receiver == 0:
            try:
                _arm_parent_death(parent)
                # The lifetime writer belongs only to the host controller.
                # Retaining it in a worker would defeat parent-death cleanup.
                _close_except({out_write})
                os.kill(os.getpid(), signal.SIGSTOP)
                data = operation(outer.path)
                require(type(data) is bytes and len(data) <= limits.output_bytes,
                        "WHOLE_RUN_OUTPUT", "bounded receiver result bytes required")
                offset = 0
                while offset < len(data): offset += os.write(out_write, data[offset:])
                os._exit(0)
            except BaseException as exc:
                try:
                    failure = {"format": "Permansson.App.NativePipelineFailure.v2", "type": type(exc).__name__,
                               "code": getattr(exc, "code", "RECEIVER_FAILURE"), "message": str(exc)[:2048],
                               "native_failure": getattr(exc, "native_failure", None), "mathematical_result": None}
                    raw = json.dumps(failure, ensure_ascii=True).encode("ascii")
                    if len(raw) <= min(16384, limits.output_bytes):
                        offset = 0
                        while offset < len(raw): offset += os.write(out_write, raw[offset:])
                except BaseException: pass
                os._exit(125)
        _wait_stopped(receiver, statuses); receiver_leaf.attach_stopped_child(receiver)
        close(out_write); os.set_blocking(out_read, False)
        outer.set_owned_child_reaper(reap)
        os.kill(receiver, signal.SIGCONT)
        data = bytearray(); eof = False
        while not eof or receiver not in statuses:
            reap()
            require(guard not in statuses, "WHOLE_RUN_GUARD", "enclosing guard exited during execution")
            sample = outer.sample()
            outer.ledger.observe_trusted_overhead(cpu_us=(time.process_time_ns() - start_cpu + 999) // 1000,
                memory_peak_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024)
            ready = select.select([out_read, report_read] + ([] if cancellation_fd is None else [cancellation_fd]), [], [], 0.005)[0]
            require(cancellation_fd is None or cancellation_fd not in ready,
                    "WHOLE_RUN_CANCELLED", "receiver cancelled the entire native pipeline")
            if report_read in ready:
                marker = os.read(report_read, 1)
                # EOF is guard loss, including the final receiver-read
                # iteration. It must not be interpreted as a success marker.
                raise AppError("WHOLE_RUN_GUARD", "enclosing lifetime guard closed or interrupted the pipeline")
            if out_read in ready and not eof:
                block = os.read(out_read, 65536)
                if block:
                    outer.ledger.charge_output(len(block)); outer.ledger.charge_work(len(block)); data.extend(block)
                else: eof = True
        if os.waitstatus_to_exitcode(statuses[receiver]) != 0:
            error = AppError("PIPELINE_EXECUTION", "contained receiver or native stage failed; no mathematical result")
            error.receiver_exit_code = os.waitstatus_to_exitcode(statuses[receiver])
            error.receiver_failure_bytes = bytes(data)
            raise error
        reap()
        _require_guard_live(report_read, guard, statuses)
        # Closing the host-only lifetime descriptor makes the guard kill the
        # enclosing domain (including itself). Completion also requires the
        # authentic domain counters to become empty after known-child reaping.
        close(life_write)
        outer.kill_and_wait(); reap()
        # Guard shutdown, cancellation bookkeeping and final child reaping are
        # part of the same counters. Never freeze the last *running* sample.
        outer.sample()
        result = bytes(data)
        receiver_leaf.close(); receiver_leaf = None
        guard_leaf.close(); guard_leaf = None
        outer.sample()
        ledger = outer.ledger  # Retain cumulative counters after domain removal.
        outer.close(); outer = None; closed = True
        for fd in tuple(fds): close(fd)
        # All potentially blocking process/domain cleanup precedes publication.
        # Subsequent host CPU, memory and elapsed wall time still charge the
        # retained ledger, even though its empty kernel domain no longer exists.
        return _finish_receiver_result(result, ledger, start_cpu, receiver_decode, publication,
                                       cancellation_fd)
    except BaseException as exc:
        if outer is not None:
            try:
                outer.kill_and_wait(); reap()
                exc.whole_run_observation = {"accounting": outer.ledger.snapshot(),
                    "kernel_after_cleanup": asdict(outer.observe()), "mathematical_result": None,
                    "aggregate_enforcement_qualified": False, "release_authorized": False}
            except BaseException: pass
        elif ledger is not None:
            exc.whole_run_observation = {"accounting": ledger.snapshot(), "kernel_domain_removed": True,
                "mathematical_result": None, "aggregate_enforcement_qualified": False, "release_authorized": False}
        raise
    finally:
        if not closed:
            if outer is not None:
                try: outer.kill_and_wait()
                except BaseException: pass
            for pid in (receiver, guard):
                if pid is not None and pid not in statuses:
                    try: os.kill(pid, signal.SIGKILL)
                    except ProcessLookupError: pass
                    try: os.waitpid(pid, 0)
                    except ChildProcessError: pass
            for domain in (receiver_leaf, guard_leaf, outer):
                if domain is not None:
                    try: domain.close()
                    except BaseException: pass
        for fd in tuple(fds): close(fd)
