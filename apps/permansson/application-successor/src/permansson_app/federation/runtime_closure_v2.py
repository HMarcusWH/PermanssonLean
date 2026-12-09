"""Receiver-pinned, private read-only runtime images for native qualification.

Every pathname visible after chroot is copied from a finite, independently
pinned inventory. Missing libraries fail at exec; host libraries, HOME, PATH,
network, writable caches and inherited descriptors are not fallback inputs.
This is preparation for a privileged candidate, not platform admission.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import struct

from ..identity import canonical_bytes
from ..strict_json import strict_loads
from .aggregate_budget_v2 import require
from .provider_artifacts_v2 import _read, _asset

FORMAT = "Permansson.App.RuntimeClosure.v2"
MAX_FILES, MAX_TOTAL, MAX_FILE = 8192, 1024**3, 128 * 1024**2


def relative_path(value):
    require(type(value) is str and 0 < len(value) <= 512 and "\\" not in value
            and "\0" not in value, "RUNTIME_CLOSURE", "invalid runtime asset path")
    path = PurePosixPath(value)
    require(not path.is_absolute() and str(path) == value and
            all(part not in ("", ".", "..") for part in path.parts),
            "RUNTIME_CLOSURE", "runtime path must be canonical and relative")
    require(path.parts[0] not in ("proc", "sys", "dev", "input"),
            "RUNTIME_CLOSURE", "runtime path collides with reserved receiver directory")
    return value


def executable_elf(raw):
    """Inspect an ELF without executing ldd or any provider-controlled program."""
    require(type(raw) is bytes and 64 <= len(raw) <= MAX_FILE and
            raw[:7] == b"\x7fELF\x02\x01\x01", "RUNTIME_CLOSURE", "ELF64 x86_64 required")
    kind, machine, version, entry, offset, _, _, ehsize, phsize, count, *_ = struct.unpack_from("<HHIQQQIHHHHHH", raw, 16)
    require(kind in (2, 3) and machine == 62 and version == 1 and ehsize == 64
            and phsize == 56 and 1 <= count <= 256 and offset >= 64
            and offset + count * phsize <= len(raw) and entry > 0,
            "RUNTIME_CLOSURE", "unsupported ELF executable or program table")
    interpreter, loads = None, 0
    for index in range(count):
        tag, flags, start, _, _, size, memory, _ = struct.unpack_from("<IIQQQQQQ", raw, offset + index * phsize)
        require(start + size <= len(raw) and size <= memory,
                "RUNTIME_CLOSURE", "malformed ELF segment")
        require(tag != 0x6474E551 or not flags & 1,
                "RUNTIME_CLOSURE", "executable stack outside runtime profile")
        loads += tag == 1
        if tag == 3:
            require(interpreter is None and 2 <= size <= 512,
                    "RUNTIME_CLOSURE", "invalid ELF interpreter segment")
            value = raw[start:start + size]
            require(value.endswith(b"\0") and b"\0" not in value[:-1],
                    "RUNTIME_CLOSURE", "invalid ELF interpreter string")
            try: interpreter = value[:-1].decode("ascii")
            except UnicodeError as exc: raise ValueError("non-ASCII ELF interpreter") from exc
            require(interpreter.startswith("/"), "RUNTIME_CLOSURE", "relative ELF interpreter")
            relative_path(interpreter[1:])
    require(loads > 0, "RUNTIME_CLOSURE", "ELF has no load segment")
    return {"abi": "linux-x86_64", "interpreter": interpreter, "kind": kind}


@dataclass(frozen=True)
class RuntimeClosure:
    root: Path
    manifest_sha256: str

    def __post_init__(self):
        require(type(self.root) is type(Path()) and self.root.is_absolute()
                and len(self.manifest_sha256) == 64
                and all(c in "0123456789abcdef" for c in self.manifest_sha256),
                "RUNTIME_CLOSURE", "absolute runtime root and independent manifest pin required")


def inspect_runtime(closure):
    require(type(closure) is RuntimeClosure and closure.root == closure.root.resolve(),
            "RUNTIME_CLOSURE", "receiver-owned unlinked runtime closure required")
    raw, _ = _read(closure.root / "runtime_manifest.v2.json", 2 * 1024**2)
    require(sha256(raw).hexdigest() == closure.manifest_sha256,
            "RUNTIME_CLOSURE", "runtime manifest differs from receiver pin")
    value = strict_loads(raw, max_bytes=2 * 1024**2)
    require(type(value) is dict and set(value) == {"format", "files", "programs", "toolchain"}
            and value["format"] == FORMAT and type(value["toolchain"]) is str
            and 0 < len(value["toolchain"]) <= 256,
            "RUNTIME_CLOSURE", "unsupported runtime manifest")
    assets, programs = value["files"], value["programs"]
    require(type(assets) is dict and 0 < len(assets) <= MAX_FILES
            and type(programs) is dict and 0 < len(programs) <= 32,
            "RUNTIME_CLOSURE", "bounded runtime assets and programs required")
    total = 0
    for name, row in assets.items():
        relative_path(name)
        require(name != "runtime_manifest.v2.json" and type(row) is dict
                and set(row) == {"sha256", "bytes", "executable"}
                and type(row["bytes"]) is int and 0 <= row["bytes"] <= MAX_FILE
                and type(row["executable"]) is bool,
                "RUNTIME_CLOSURE", "invalid runtime asset descriptor")
        digest, _, _ = _asset(closure.root / name, row["bytes"])
        require(digest == row["sha256"], "RUNTIME_CLOSURE", "runtime asset hash differs")
        total += row["bytes"]
        require(total <= MAX_TOTAL, "RUNTIME_CLOSURE", "runtime closure exceeds byte budget")
    for identifier, name in programs.items():
        require(type(identifier) is str and 0 < len(identifier) <= 96 and
                all(c in "abcdefghijklmnopqrstuvwxyz0123456789_.-" for c in identifier)
                and name in assets and assets[name]["executable"],
                "RUNTIME_CLOSURE", "program is absent or not executable")
        image, _ = _read(closure.root / name, MAX_FILE)
        parsed = executable_elf(image)
        if parsed["interpreter"] is not None:
            interpreter = parsed["interpreter"][1:]
            require(interpreter in assets and assets[interpreter]["executable"],
                    "RUNTIME_CLOSURE", "dynamic interpreter is absent from closure")
    observed, stack, count = set(), [closure.root], 0
    while stack:
        for path in stack.pop().iterdir():
            count += 1
            require(count <= 4 * MAX_FILES and not path.is_symlink(),
                    "RUNTIME_CLOSURE", "linked or excessive runtime inventory")
            info = path.lstat()
            if stat.S_ISDIR(info.st_mode): stack.append(path)
            else:
                require(stat.S_ISREG(info.st_mode), "RUNTIME_CLOSURE", "special runtime asset")
                observed.add(path.relative_to(closure.root).as_posix())
    require(observed == set(assets) | {"runtime_manifest.v2.json"},
            "RUNTIME_CLOSURE", "extra or missing runtime asset")
    require(_read(closure.root / "runtime_manifest.v2.json", 2 * 1024**2)[0] == raw,
            "RUNTIME_CLOSURE", "manifest changed during verification")
    return {**value, "manifest_sha256": closure.manifest_sha256,
            "closure_sha256": sha256(canonical_bytes(assets)).hexdigest(), "bytes": total}


def materialize_runtime(closure, destination, charge_work):
    """Snapshot verified bytes before launch; never expose the mutable source root."""
    inspected = inspect_runtime(closure)
    destination = Path(destination)
    require(destination == destination.resolve() and destination.is_dir()
            and not any(destination.iterdir()), "RUNTIME_CLOSURE", "empty private destination required")
    copied = []
    try:
        destination.chmod(0o700)
        for relative, row in inspected["files"].items():
            # A second exact read detects a source swap after the inventory pass.
            raw, _ = _read(closure.root / relative, MAX_FILE)
            require(len(raw) == row["bytes"] and sha256(raw).hexdigest() == row["sha256"],
                    "RUNTIME_CLOSURE", "runtime changed before snapshot")
            charge_work(max(1, (len(raw) + 4095) // 4096))
            target = destination / relative
            target.parent.mkdir(parents=True, exist_ok=True, mode=0o755)
            with target.open("xb") as stream: stream.write(raw)
            target.chmod(0o555 if row["executable"] else 0o444)
            copied.append(relative)
        (destination / "input").mkdir(mode=0o555)
        for parent, directories, _ in os.walk(destination, topdown=False):
            for name in directories: (Path(parent) / name).chmod(0o555)
        destination.chmod(0o555)
        return inspected
    except BaseException:
        destination.chmod(0o700)
        for name in copied:
            parent = (destination / name).parent
            while parent != destination: parent.chmod(0o700); parent = parent.parent
        for path in tuple(destination.iterdir()):
            if path.is_dir(): shutil.rmtree(path)
            else: path.unlink()
        destination.chmod(0o555)
        raise
