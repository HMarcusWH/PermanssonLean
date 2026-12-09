"""I05 receiver-owned staged accounting harness and disabled live dispatch.

The only current output is a bounded *observation* receipt. No arbitrary
executable/argv is accepted. A future externally qualified backend must attach
before execution, prevent cgroup escape, enforce aggregate write limits, stop
and reap descendants, and bind actual measurements. This module cannot supply
that missing authority by comparing a candidate's claimed counters.
"""
from __future__ import annotations

import ctypes
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
import tempfile
from .aggregate_budget_v2 import AggregateLedger, AggregateLimits, require
from .platform_contract_v2 import probe
from ..errors import AppError


def reject_external_execution(parent=Path("/sys/fs/cgroup")):
    status=probe(parent)
    reason=",".join(status["readiness_blockers"]) or "REAL_DESCENDANT_BOUNDARY_NOT_QUALIFIED"
    raise AppError("PLATFORM_UNQUALIFIED", "external multi-process execution disabled: "+reason)


def _new_target(path):
    path=Path(path).absolute()
    require(path.parent.is_dir() and path.parent==path.parent.resolve() and not os.path.lexists(path),"observation output must be a fresh unlinked path")
    return path


def _atomic_new(staged, output):
    # Linux no-replace rename: an existing result is never overwritten, even
    # if another process creates it after the first path check.
    require(sys.platform=="linux","atomic candidate observation publication requires Linux","PLATFORM_UNQUALIFIED")
    libc=ctypes.CDLL(None,use_errno=True)
    rename=getattr(libc,"renameat2",None)
    require(rename is not None,"no-replace rename unavailable","PLATFORM_UNQUALIFIED")
    rename.argtypes=(ctypes.c_int,ctypes.c_char_p,ctypes.c_int,ctypes.c_char_p,ctypes.c_uint)
    rename.restype=ctypes.c_int
    if rename(-100,os.fsencode(staged),-100,os.fsencode(output),1):
        err=ctypes.get_errno();raise OSError(err,os.strerror(err),str(output))


class StagedObservation:
    """Receiver-authored evidence files only; charge bytes before each write.

    This is not a filesystem sandbox or a provider result publisher. A future
    worker backend must separately meter all writes, even overwritten/deleted
    files. A nonzero stage exit, missing stage or surviving process blocks
    publication. Always marks outputs as unqualified observations.
    """
    def __init__(self, output, limits, initial):
        require(type(limits) is AggregateLimits,"typed limits required")
        self.output=_new_target(output)
        self.ledger=AggregateLedger(limits,initial)
        self._temp=tempfile.TemporaryDirectory(prefix=".aggregate-observation-",dir=self.output.parent)
        self._root=Path(self._temp.name)/"evidence";self._root.mkdir(mode=0o700)
        self._published=False
        self._files={}

    def __enter__(self):return self
    def __exit__(self,*_):self.close()
    def close(self):self._temp.cleanup()

    def write(self,name,data,*,stream=False):
        require(not self._published and type(name) is str and len(name)<=120 and name not in (".","..","observation.json") and
                all(c.isascii() and (c.isalnum() or c in "_.-") for c in name) and bool(name),"invalid evidence filename")
        require(type(data) is bytes and type(stream) is bool,"literal bytes and stream role required")
        # Counts every attempt, including an unsuccessful write. The ledger
        # does not reset or silently replace an existing artifact.
        self.ledger.charge(**({"stream_bytes":len(data)} if stream else {"emitted_bytes":len(data)}))
        try:
            with (self._root/name).open("xb") as f:f.write(data)
            self._files[name]={"bytes":len(data),"sha256":sha256(data).hexdigest(),"stream":stream}
        except OSError:
            # Irrecoverable within this session.
            self.ledger.cancel()

    def publish(self,final_sample):
        require(not self._published,"observation already published")
        # Only receiver-authored files are allowed in this observation directory.
        require({p.name for p in self._root.iterdir()}==set(self._files),"untracked staged evidence")
        for name,expected in self._files.items():
            p=self._root/name
            require(not p.is_symlink() and p.is_file() and p.stat().st_size==expected["bytes"] and
                    sha256(p.read_bytes()).hexdigest()==expected["sha256"],"staged evidence changed")
        report=self.ledger.finish(final_sample)
        report["files"]={k:dict(v) for k,v in sorted(self._files.items())}
        report["observer_metadata_outside_kernel_sample"]=True
        # Fixed small observer-owned report, distinct from worker output;
        # charge it in the external candidate's final stage in a future admitted
        # backend. For this inactive harness include and enforce its byte count
        # explicitly rather than hiding the final output overhead.
        report["scope"]="LOCAL_OBSERVATION_ONLY_NO_PROVIDER_RESULT"
        report["worker_output_bytes"]=report["output_bytes"]
        report["observation_report_bytes"]=0
        retained=sum(v["bytes"] for v in self._files.values())
        require(retained<=report["worker_output_bytes"],"unmetered evidence bytes")
        report["total_charged_bytes"]=report["worker_output_bytes"]
        report["total_published_bytes"]=retained
        for _ in range(10):
            raw=(json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
            total=report["worker_output_bytes"]+len(raw)
            if (report["observation_report_bytes"],report["total_charged_bytes"],report["total_published_bytes"])==(len(raw),total,retained+len(raw)):break
            report["observation_report_bytes"]=len(raw);report["total_charged_bytes"]=total;report["total_published_bytes"]=retained+len(raw)
        else:raise AppError("BUDGET_OUTPUT","cannot stabilize observation metadata size")
        require(total<=report["limits"]["output_bytes"],"final observation exceeds combined output cap","BUDGET_OUTPUT")
        with (self._root/"observation.json").open("xb") as f:f.write(raw)
        _atomic_new(self._root,self.output)
        self._published=True
        return report
