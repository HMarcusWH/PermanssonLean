"""Observed platform prerequisites, distinct from aggregate-backend admission.

No multiple-process backend has completed the required real-kernel controls in
this version. A cgroup2 mount or writable delegation alone is insufficient:
worker isolation, cumulative accounting and independent descendant cleanup
also need their own actual execution evidence.
"""
from __future__ import annotations

import os
from pathlib import Path
import platform
import sys

from ..errors import AppError

REQUIRED_KERNEL_CONTROLS = (
    "joint_cpu_usage_exceeds_single_run_budget",
    "joint_memory_peak_exceeds_single_run_budget",
    "descendant_survives_leader_exit_is_killed",
    "cancellation_kills_all_descendants",
    "supervisor_death_kills_all_descendants",
    "worker_cannot_move_out_of_cgroup",
    "worker_cannot_reset_accounting_or_limits",
    "fork_expansion_hits_pids_max",
    "failed_attempt_usage_remains_charged",
    "combined_stream_and_artifact_output_exhaustion",
    "no_network_or_source_fetch_during_execution",
    "atomic_publication_only_after_quiescent_success",
)
# Receiver source, never a request-controlled flag. There is deliberately no
# setter or an "allow unqualified" environment variable.
ADMITTED_AGGREGATE_BACKENDS: tuple[str, ...] = ()


def _small_text(path: Path, limit=65536):
    try:
        with path.open("r", encoding="ascii") as stream:
            value = stream.read(limit + 1)
        return value if len(value) <= limit else None
    except (OSError, UnicodeError):
        return None


def inspect_platform() -> dict:
    root = Path("/sys/fs/cgroup")
    controllers = _small_text(root / "cgroup.controllers", 4096)
    mounts = _small_text(Path("/proc/self/mountinfo"))
    mounted_v2 = bool(mounts and any(
        " - cgroup2 " in line and len(line.split()) >= 5 and
        line.split()[4] == "/sys/fs/cgroup" for line in mounts.splitlines()
    ))
    files = ("cpu.stat", "memory.current", "memory.peak", "memory.events",
             "pids.current", "pids.events", "cgroup.events", "cgroup.kill")
    present = {name: (root / name).is_file() for name in files}
    reasons = []
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        reasons.append("UNSELECTED_OS_OR_ARCHITECTURE")
    if sys.implementation.name != "cpython" or sys.version_info[:2] not in ((3, 12), (3, 13)):
        reasons.append("UNSELECTED_INTERPRETER")
    if not mounted_v2:
        reasons.append("CGROUP2_MOUNT_UNAVAILABLE")
    if controllers is None or not {"cpu", "memory", "pids"} <= set(controllers.split()):
        reasons.append("REQUIRED_CONTROLLERS_UNAVAILABLE")
    if not root.is_dir() or not os.access(root, os.W_OK):
        reasons.append("CGROUP_DELEGATION_NOT_WRITABLE")
    if not all(present.values()):
        reasons.append("REQUIRED_KERNEL_COUNTER_OR_KILL_INTERFACE_UNAVAILABLE")
    reasons.extend(("PRIVILEGE_SEPARATION_NOT_QUALIFIED",
                    "DESCENDANT_LIFETIME_NOT_QUALIFIED",
                    "AGGREGATE_BACKEND_NOT_ADMITTED"))
    return {
        "format": "Permansson.App.AggregatePlatformObservation.v2",
        "system": platform.system(), "machine": platform.machine(),
        "python": platform.python_version(),
        "euid": os.geteuid() if hasattr(os, "geteuid") else None,
        "cgroup2_mounted": mounted_v2,
        "controllers_observed": controllers.split() if controllers is not None else [],
        "interfaces_observed": present,
        "writable_mount_observed": root.is_dir() and os.access(root, os.W_OK),
        "status": "BLOCKED_KERNEL_QUALIFICATION",
        "reasons": reasons,
        "unexecuted_kernel_controls": list(REQUIRED_KERNEL_CONTROLS),
        "admitted_backends": list(ADMITTED_AGGREGATE_BACKENDS),
        "aggregate_enforcement_qualified": False,
        "single_worker_policy_changed": False,
    }


def require_aggregate_backend() -> None:
    raise AppError(
        "PLATFORM_UNQUALIFIED",
        "multiple-process execution has no admitted aggregate containment backend; "
        "a mounted cgroup, cpu.max rate, polling, or per-process rlimits cannot substitute "
        "for qualified cumulative accounting, privilege separation and descendant cleanup",
    )
