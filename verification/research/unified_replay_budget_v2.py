"""Measure a local rehearsal of the inactive workflow without granting authority."""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import re
import resource
import shutil
import sys
from threading import Event, Thread
import time

from verification.research import unified_installed_qualification as q
from verification.research import unified_policy_transition_v2 as policy


PRODUCER = {"source": 5, "py312": 5, "py313": 5, "dependencies": 10, "build": 60,
            "anchor": 5, "replay": 245, "delivery": 5}
FAILURE_ONLY = {"record_failure": 1, "upload_failure": 5}
VERIFIER = ("verifier.checkout", "verifier.py313", "verifier.verify", "verifier.delivery")
JOBS = {"producer": 360, "verifier": 20}
HISTORY = {"historical.build.one": 20, "historical.build.two": 20,
           **{"historical." + platform: 120 for platform in q.PLATFORMS}, "pr155": 240}
INNER = (*HISTORY, "candidate.source_suite", "candidate.build.one", "candidate.build.two",
         "candidate.sdist.0", "candidate.sdist.1",
         *(route + "." + platform for route in q.ROUTES for platform in q.PLATFORMS),
         "receiving")
STAGES = (*PRODUCER, *VERIFIER)
LIMITS = {**JOBS, **PRODUCER, **HISTORY, **{key: 20 for key in INNER if
          key.startswith(("candidate.build.", "candidate.sdist."))}}


def inspect_staging(repo=q.ROOT):
    """Check the staged contract and derive its limits without executing it."""
    repo = Path(repo)
    verified = policy.validate_staging(repo)
    raw = (repo / policy.WORKFLOW).read_bytes()
    q.need(q.sha(raw) == policy.STAGED_WORKFLOW_SHA256, "staged bytes changed")
    limits = [int(v) for v in re.findall(rb"(?m)^ +timeout-minutes: (\d+)$", raw)]
    q.need(limits == [JOBS["producer"], *PRODUCER.values(), *FAILURE_ONLY.values(), JOBS["verifier"]],
           "staged timeout sequence changed")
    count = len(verified["manifest"]["active_workflows_preserved_sha256"])
    q.need(count == 26, "preserved workflow count changed")
    return {"staging": verified["status"], "workflow_sha256": q.sha(raw),
            "active_workflows_preserved": count,
            "source_commit": q.git(repo, "rev-parse", "HEAD").decode().strip(),
            "source_tree": q.git(repo, "rev-parse", "HEAD^{tree}").decode().strip()}


def _cpu():
    return sum(r.ru_utime + r.ru_stime for r in
               (resource.getrusage(resource.RUSAGE_SELF), resource.getrusage(resource.RUSAGE_CHILDREN)))


def _summary(identity, observations):
    missing = [name for name in (*JOBS, *STAGES, *INNER) if name not in observations]
    failed = [name for name, row in observations.items() if not row["completed"]]
    remaining = {name: LIMITS[name] * 60 - row["wall_seconds"]
                 for name, row in observations.items() if name in LIMITS}
    exhausted = [name for name, value in remaining.items() if value <= 0]
    slowest = max((key for key in STAGES if key in observations),
                  key=lambda key: observations[key]["wall_seconds"], default=None)
    return {**identity, "status": ("FAILED_OR_EXHAUSTED" if failed or exhausted else
                                  "UNKNOWN" if missing else "OBSERVED_WITHIN_LIMITS"),
            "hosted_cold_feasibility": "UNKNOWN", "release_authorized": False,
            "activation_authorized": False, "limits_minutes": dict(LIMITS),
            "failure_only_minutes": dict(FAILURE_ONLY),
            "producer_step_ceiling_minutes": sum(PRODUCER.values()) + sum(FAILURE_ONLY.values()),
            "historical_command_ceiling_minutes": sum(HISTORY.values()),
            "observations": {k: dict(v) for k, v in observations.items()},
            "missing": missing, "failed": failed,
            "exhausted": exhausted, "remaining_seconds": remaining, "slowest_step": slowest}


class Rehearsal:
    """Single-use observer for a trusted, sequential cold-run driver on Linux.

    Enter job, step and replay substep scopes around the actual work. Let errors
    propagate. No timing fields or completion flags are accepted from a file.
    """

    def __init__(self, scratch, repo=q.ROOT):
        q.need(sys.platform == "linux", "Linux resource semantics required")
        self.repo = Path(repo)
        self.scratch = Path(scratch).resolve(strict=True)
        q.need(self.scratch.is_dir() and not any(self.scratch.iterdir()), "fresh scratch required")
        self.identity = inspect_staging(self.repo)
        self._check_source()
        self._rows = {}
        self._stack = []
        self._sequence = iter(self._events())
        self._failed = False

    def _check_source(self):
        q.source_identity(self.repo, self.identity["source_commit"], self.identity["source_tree"])

    @staticmethod
    def _events():
        for job, steps in (("producer", PRODUCER), ("verifier", VERIFIER)):
            yield (job,)
            for step in steps:
                yield job, step
                if step == "replay":
                    for part in INNER:
                        yield job, step, part

    @contextmanager
    def stage(self, name):
        path = (*self._stack, name)
        if self._failed or next(self._sequence, None) != path:
            self._failed = True
            raise ValueError("unexpected or repeated stage: " + str(name))
        self._stack.append(name)
        initial = shutil.disk_usage(self.scratch).free
        minimum = initial
        stop = Event()
        errors = []

        def sample():
            nonlocal minimum
            while not stop.wait(0.5):
                try:
                    minimum = min(minimum, shutil.disk_usage(self.scratch).free)
                except OSError as error:
                    errors.append(error)
                    break

        sampler = Thread(target=sample, daemon=True)
        sampler.start()
        start, cpu = time.monotonic_ns(), _cpu()
        completed = False
        try:
            yield
            q.need(not errors and not self._failed, "incomplete measurement")
            completed = True
        finally:
            elapsed = (time.monotonic_ns() - start) / 1_000_000_000
            stop.set()
            sampler.join()
            self._stack.pop()
            self._failed |= not completed
            end = shutil.disk_usage(self.scratch).free
            self._rows[name] = {
                "completed": completed, "wall_seconds": elapsed, "cpu_seconds": _cpu() - cpu,
                "free_bytes_start": initial, "free_bytes_end": end,
                "min_sampled_free_bytes": min(minimum, end),
                "process_peak_rss_bytes": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024,
                "largest_child_peak_rss_bytes": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * 1024,
            }

    def report(self):
        q.need(not self._stack, "measurement still running")
        self._check_source()
        q.need(inspect_staging(self.repo) == self.identity, "staging changed during measurement")
        result = _summary(self.identity, self._rows)
        if self._failed:
            result["status"] = "FAILED_OR_EXHAUSTED"
        return result


def main():
    parser = argparse.ArgumentParser(description="Inspect inactive workflow budgets without running it")
    parser.add_argument("--repo", type=Path, default=q.ROOT)
    args = parser.parse_args()
    print(json.dumps(_summary(inspect_staging(args.repo), {}), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
