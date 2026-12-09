"""Read-only Linux cgroup v2 readiness and counter observation.

This never delegates, moves, kills or launches a process. It cannot certify
exclusive ownership, no escape, filesystem quota or network containment.
No observed platform becomes an admitted external execution backend here.
"""
from __future__ import annotations

import os
from pathlib import Path
import platform
import re
import sys
import time
from .aggregate_budget_v2 import AggregateLimits, KernelSample, bounded_int, require

CONTROLLERS = frozenset(("cpu","memory","pids"))
READ_FILES = ("cpu.stat","memory.peak","memory.events","pids.peak","pids.events","pids.current","cgroup.events")
LIMIT_FILES = ("memory.max","memory.swap.max","memory.oom.group","pids.max","cpu.max")
REQUIRED_BOUNDARIES = ("fresh_exclusive_descendant_group","atomic_pre_execution_attachment","worker_cannot_move_or_expand_group",
                       "no_network_or_source_fetch","bounded_write_surface","cumulative_cpu_cancellation_and_final_check",
                       "cgroup_kill_and_quiescence","actual_platform_discriminator_replay")


def _decimal(value):
    require(type(value) is str and re.fullmatch(r"0|[1-9][0-9]{0,18}",value),"invalid kernel counter")
    return bounded_int(int(value))


def fields(text):
    require(type(text) is str and len(text)<=65536,"kernel record exceeds limit")
    result={}
    for line in text.splitlines():
        items=line.split()
        require(len(items)==2 and re.fullmatch(r"[A-Za-z0-9_.-]+",items[0]) and items[0] not in result,"malformed or duplicate kernel counter")
        result[items[0]]=_decimal(items[1])
    return result


def _unescape_mount(value):
    return re.sub(r"\\([0-7]{3})",lambda m:chr(int(m.group(1),8)),value)


def cgroup_mount(path, mountinfo):
    path=Path(path).absolute()
    candidates=[]
    for line in mountinfo.splitlines():
        before, sep, after=line.partition(" - ")
        a,b=before.split(),after.split()
        if sep and len(a)>=6 and len(b)>=3:
            mount=Path(_unescape_mount(a[4]))
            if path.is_relative_to(mount):
                candidates.append((mount,"ro" in a[5].split(',') or "ro" in b[2].split(','),b[0]))
    require(bool(candidates),"path is not on observed cgroup2 mount","PLATFORM_UNQUALIFIED")
    depth=max(len(x[0].parts) for x in candidates)
    deepest=[x for x in candidates if len(x[0].parts)==depth]
    require(len(deepest)==1 and deepest[0][2]=="cgroup2","ambiguous or shadowed cgroup mount","PLATFORM_UNQUALIFIED")
    mount,ro,_=deepest[0]
    return mount,ro


def probe(parent=Path("/sys/fs/cgroup")):
    """A readiness observation, not an attestation or test of enforcement."""
    reasons=[]; details={}
    if not (sys.platform=="linux" and platform.machine()=="x86_64" and
            sys.implementation.name=="cpython" and sys.version_info[:2] in ((3,12),(3,13))):
        reasons.append("UNSUPPORTED_OS_ARCH_OR_INTERPRETER")
    try:
        path=Path(parent).absolute()
        require(path==path.resolve() and path.is_dir(),"linked or missing cgroup parent")
        mount,ro=cgroup_mount(path,Path("/proc/self/mountinfo").read_text())
        details={"path":str(path),"mount":str(mount),"read_only":ro or bool(os.statvfs(path).f_flag & os.ST_RDONLY)}
        if path==mount:reasons.append("SHARED_MOUNT_ROOT_NOT_DEDICATED")
        if details["read_only"] or not os.access(path,os.W_OK):reasons.append("NO_WRITABLE_DELEGATION")
        available=set((path/"cgroup.controllers").read_text().split())
        enabled=set((path/"cgroup.subtree_control").read_text().split())
        details.update(available_controllers=sorted(available),enabled_controllers=sorted(enabled))
        if not CONTROLLERS <= available or not CONTROLLERS <= enabled:reasons.append("MISSING_ENABLED_CONTROLLERS")
        if not (path/"cgroup.kill").is_file():reasons.append("CGROUP_KILL_UNAVAILABLE")
        if not all((path/name).is_file() for name in READ_FILES):reasons.append("REQUIRED_COUNTERS_UNAVAILABLE")
        if (path/"cgroup.procs").read_text().strip():reasons.append("PARENT_NOT_EMPTY")
    except (OSError,ValueError,RuntimeError) as exc:
        reasons.append("CGROUP_READINESS_UNOBSERVED:"+type(exc).__name__)
    return {"format":"Permansson.App.AggregatePlatformProbe.v2","platform":platform.system(),"architecture":platform.machine(),
            "python":platform.python_version(),"details":details,"readiness_blockers":reasons,
            "kernel_containment_qualified":False,"resource_admitted":False,
            "remaining_boundary_evidence":list(REQUIRED_BOUNDARIES),"native_execution":"DISABLED_PENDING_REAL_QUALIFICATION"}


def parse_sample(group, clock_ns, records):
    require(type(records) is dict and set(records)==set(READ_FILES),"incomplete kernel record inventory")
    cpu=fields(records["cpu.stat"]);mem=fields(records["memory.events"]);tasks=fields(records["pids.events"]);group_events=fields(records["cgroup.events"])
    require("usage_usec" in cpu and {"max","oom","oom_kill"}<=set(mem) and "max" in tasks and group_events.get("populated") in (0,1),"missing required kernel counter")
    return KernelSample(group,clock_ns,cpu["usage_usec"],_decimal(records["memory.peak"].strip()),
        _decimal(records["pids.peak"].strip()),_decimal(records["pids.current"].strip()),bool(group_events["populated"]),
        mem["max"],mem["oom"],mem["oom_kill"]+mem.get("oom_group_kill",0),tasks["max"])


def check_leaf_limits(records, limits):
    require(type(limits) is AggregateLimits and type(records) is dict and set(records)==set(LIMIT_FILES),"incomplete leaf limit policy")
    memory=_decimal(records["memory.max"].strip());tasks=_decimal(records["pids.max"].strip())
    require(0<memory<=limits.memory_bytes and 0<tasks<=limits.tasks,"kernel limits exceed selected budget")
    require(records["memory.swap.max"].strip()=="0" and records["memory.oom.group"].strip()=="1","swap or partial OOM behavior not selected")
    parts=records["cpu.max"].split()
    require(len(parts)==2 and _decimal(parts[0])>0 and _decimal(parts[1])>0,"finite CPU rate required for monitoring")
    return {"memory_max":memory,"pids_max":tasks,"cpu_rate":parts,"cpu_rate_is_cumulative_limit":False,"resource_admitted":False}


class CgroupObserver:
    """Read actual kernel counters through an open group directory descriptor.

    Operator-only observation of a supplied group; no mutation. In particular,
    reading a live shared mount does not establish a fresh dedicated group.
    """
    def __init__(self,path):
        require(sys.platform=="linux","cgroup observation requires Linux","PLATFORM_UNQUALIFIED")
        self.path=Path(path).absolute()
        require(self.path==self.path.resolve(),"linked cgroup path")
        cgroup_mount(self.path,Path("/proc/self/mountinfo").read_text())
        self.fd=os.open(self.path,os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW|os.O_CLOEXEC)
        self.identity=os.fstat(self.fd)
        self.group=f"{self.identity.st_dev}:{self.identity.st_ino}"

    def close(self):
        if self.fd is not None:
            os.close(self.fd);self.fd=None

    def __enter__(self):return self
    def __exit__(self,*_):self.close()

    def _read(self,name):
        require(self.fd is not None and name in READ_FILES+LIMIT_FILES,"closed or unselected kernel record")
        info=self.path.stat()
        require((info.st_dev,info.st_ino)==(self.identity.st_dev,self.identity.st_ino),"group path replaced")
        fd=os.open(name,os.O_RDONLY|os.O_NOFOLLOW|os.O_CLOEXEC,dir_fd=self.fd)
        with os.fdopen(fd,"rb") as f:
            raw=f.read(65537)
        require(len(raw)<=65536,"kernel record exceeds read cap")
        return raw.decode("ascii","strict")

    def sample(self):
        # Read current tasks before its peak. These are separate kernel reads,
        # not an atomic snapshot. Final quiescence needs an actual stopped group.
        order=("pids.current",*tuple(x for x in READ_FILES if x!="pids.current"))
        records={name:self._read(name) for name in order}
        return parse_sample(self.group,time.monotonic_ns(),records)

    def limits(self):return {name:self._read(name) for name in LIMIT_FILES}
