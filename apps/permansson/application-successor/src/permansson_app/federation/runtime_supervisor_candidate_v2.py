"""Private runtime extension of the static qualification supervisor.

Only the selected closure's declared ELF programs are executable. Programs,
interpreters, libraries, scripts and input files are copied into a private root;
workers see a read-only mount with no proc/sys/dev, network or host PATH.
No installed or production capability is admitted by this class.
"""
from __future__ import annotations

import fcntl
from hashlib import sha256
import os
from pathlib import Path
import shutil

from .aggregate_budget_v2 import require
from .runtime_closure_v2 import RuntimeClosure, materialize_runtime, executable_elf, MAX_FILE
from .static_supervisor_candidate_v2 import (
    StaticSupervisorCandidate, F_ADD_SEALS, ALL_FILE_SEALS, _launch,
)
from .worker_supervisor_v2 import ReceiverProgram, MAX_REQUEST_BYTES


class RuntimeSupervisorCandidate(StaticSupervisorCandidate):
    def __init__(self, delegation, runtime_parent, *, closure: RuntimeClosure,
                 worker_uid, worker_gid, limits=None):
        self.runtime = None
        super().__init__(delegation, runtime_parent, worker_uid=worker_uid,
                         worker_gid=worker_gid, limits=limits)
        try:
            self.runtime = materialize_runtime(closure, self.root, self.domain.ledger.charge_work)
            self.domain.sample()
        except BaseException:
            self.close()
            raise

    def program(self, identifier):
        require(self.runtime is not None and identifier in self.runtime["programs"],
                "RUNTIME_PROGRAM", "program is absent from the pinned runtime closure")
        path = self.runtime["programs"][identifier]
        return ReceiverProgram(identifier, self.root / path, self.runtime["files"][path]["sha256"])

    def input_files(self, values):
        """Install receiver-selected files only between completely reaped stages."""
        require(not self.closed and self.domain.ledger._active is None
                and not self.domain.observe().populated,
                "RUNTIME_INPUT", "input changes require a quiescent stage boundary")
        require(type(values) is dict and 0 < len(values) <= 8,
                "RUNTIME_INPUT", "bounded receiver input mapping required")
        total = 0
        for name, raw in values.items():
            require(type(name) is str and 0 < len(name) <= 48
                    and all(c in "abcdefghijklmnopqrstuvwxyz0123456789_.-" for c in name)
                    and type(raw) is bytes, "RUNTIME_INPUT", "invalid receiver input filename or bytes")
            total += len(raw)
        require(total <= MAX_REQUEST_BYTES, "RUNTIME_INPUT", "combined stage input exceeds bound")
        self.domain.ledger.charge_work(total)
        parent = self.root / "input"
        parent.chmod(0o700)
        name = "stage-" + str(len(self.results))
        target = parent / name
        try:
            target.mkdir(mode=0o700)
            for filename, raw in values.items():
                with (target / filename).open("xb") as stream: stream.write(raw)
                (target / filename).chmod(0o444)
            target.chmod(0o555)
        finally:
            parent.chmod(0o555)
        self.domain.sample()
        return {key: "/input/" + name + "/" + key for key in values}

    def _open_program(self, program):
        expected = self.program(program.identifier)
        require(program == expected, "RUNTIME_PROGRAM", "program differs from receiver-selected closure")
        fd = os.open(program.path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
        image = None
        try:
            before = os.fstat(fd)
            raw = bytearray()
            while len(raw) <= MAX_FILE:
                block = os.read(fd, min(65536, MAX_FILE + 1 - len(raw)))
                if not block: break
                raw.extend(block)
            after = os.fstat(fd)
            require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
                    (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
                    and sha256(raw).hexdigest() == program.sha256,
                    "RUNTIME_PROGRAM", "private executable bytes changed")
            identity = executable_elf(bytes(raw))
            self.domain.ledger.charge_work(max(1, (len(raw) + 4095) // 4096))
            image = os.memfd_create("permansson-runtime-image", os.MFD_CLOEXEC | os.MFD_ALLOW_SEALING | 0x0010)
            offset = 0
            while offset < len(raw): offset += os.write(image, raw[offset:])
            os.fchmod(image, 0o555); fcntl.fcntl(image, F_ADD_SEALS, ALL_FILE_SEALS)
            os.lseek(image, 0, os.SEEK_SET)
            return image, {**identity, "sha256": program.sha256, "bytes": len(raw),
                           "identifier": program.identifier, "sealed_execution_bytes": True,
                           "closure_sha256": self.runtime["closure_sha256"]}
        except BaseException:
            if image is not None: os.close(image)
            raise
        finally:
            os.close(fd)

    def _launch_worker(self, image, input_fd, outputs, argv, parent_pid):
        # A real in-root argv[0] preserves Python/Node runtime path discovery;
        # the ELF image itself is still executed through its sealed descriptor.
        argv = ("/" + self.runtime["programs"][argv[0]], *argv[1:])
        _launch(image, input_fd, outputs, self.root, self.uid, self.gid, argv, parent_pid,
                dynamic_runtime=True)

    def _remove_root(self):
        # Only the receiver can mutate the private root; workers saw a separate
        # read-only mount and have all terminated before this cleanup.
        self.root.chmod(0o700)
        for parent, directories, _ in os.walk(self.root):
            for name in directories: (Path(parent) / name).chmod(0o700)
        shutil.rmtree(self.root)
