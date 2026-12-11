"""Read-only installed-provider identity and bounded archive materialization.

A receiver supplies the expected archive/manifest digests independently. Source
availability and matching ELF bytes never imply that a provider ran or that its
dynamic/runtime closure has aggregate containment. No download or build occurs.
"""
from __future__ import annotations

from dataclasses import dataclass
from contextlib import ExitStack
import errno
from hashlib import file_digest, sha256
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import tarfile
import tempfile

from ..errors import AppError
from ..identity import canonical_bytes
from ..strict_json import strict_loads
from ..versioning import sha256 as check_sha

FORMAT = "Permansson.App.EncabulatorInstallation.v2"
MANIFEST = "provider_manifest.v2.json"
MAX_FILES = 4096
MAX_FILE = 128 * 1024 * 1024
MAX_TOTAL = 512 * 1024 * 1024
SOURCES = {
    "E1": {"repository": "HMarcusWH/Riemann-Encabulator",
           "commit": "1b8d6de69ccd97002cb3cc40a3371183bd6850ec",
           "tree": "dd17ee483ce1f95a9e893584b18a3e6e225e5314"},
    "E2": {"repository": "HMarcusWH/Riemann-Encabulator-2",
           "commit": "488b503371d1d573824d6c4b9493afd468dec7fa",
           "tree": "24cbf774bccb938875b2f7c09977b2480762d5e1"},
}
REGISTRY = {"closed": "4734797b430cff70c3afdaa909b995d2fff2060d1bdf0d8bda492e51fa21b811",
            "conditional": "070eb520e32bd5016e8922afbdd6fb72318427b17b046837296955916b3a7e3b"}
LOCKS = {"driver": "8efd1416cdc08893ece074582dac82d1ca589a574c16b9f1be1ab2a0abfd358c",
         "verifier": "8ee9884d9bc0afb80e73cdf91402641434fae0eede7da65c2142da414f87ee34"}
COMPONENTS = frozenset({"matrix_driver", "rust_verifier", "node", "python", "planner",
                        "sdk", "reference_closed", "reference_conditional"})


def require(ok, message):
    if not ok:
        raise AppError("PROVIDER_ARTIFACTS_V2", message)


@dataclass(frozen=True)
class InstallationExpectation:
    manifest_sha256: str
    archive_sha256: str | None = None

    def __post_init__(self):
        check_sha(self.manifest_sha256)
        if self.archive_sha256 is not None:
            check_sha(self.archive_sha256)


def _relative(value):
    require(type(value) is str and 0 < len(value) <= 512 and "\\" not in value
            and "\0" not in value, "invalid provider asset path")
    path = PurePosixPath(value)
    require(not path.is_absolute() and all(part not in ("", ".", "..") for part in path.parts)
            and str(path) == value, "provider asset path escapes or is noncanonical")
    return path


def _open_ordinary(path):
    """Open through retained no-follow directory FDs, without FIFO blocking.

    resolve-then-open is not an identity boundary: an ancestor or final link
    could be replaced between those operations. Every component is opened
    relative to an already retained directory instead. Files are still hashed
    and checked for changes by their consumers below.
    """
    require(os.name == "posix" and hasattr(os, "O_NOFOLLOW"),
            "no-follow provider identity checks unavailable")
    path = Path(path).absolute()
    require(path.parts and path.parts[0] == "/" and not any(p in (".", "..") for p in path.parts),
            "noncanonical provider pathname")
    directory = os.open("/", os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)
    result = None
    try:
        for component in path.parts[1:-1]:
            next_fd = os.open(component, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC | os.O_NOFOLLOW,
                              dir_fd=directory)
            os.close(directory)
            directory = next_fd
        result = os.open(path.name, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW | os.O_NONBLOCK,
                         dir_fd=directory)
        info = os.fstat(result)
        require(stat.S_ISREG(info.st_mode), "provider asset must be an ordinary file")
        stream = os.fdopen(result, "rb")
        result = None
        return stream
    except OSError as exc:
        if exc.errno in (errno.ELOOP, errno.ENOTDIR):
            raise AppError("PROVIDER_ARTIFACTS_V2", "linked provider file or parent") from exc
        raise
    finally:
        os.close(directory)
        if result is not None:
            os.close(result)


def _read(path, maximum):
    path = Path(path).absolute()
    require(path == path.resolve(), "linked provider file or parent")
    with _open_ordinary(path) as handle:
        before = os.fstat(handle.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= maximum,
                "provider asset must be one bounded ordinary file")
        value = handle.read(maximum + 1)
        after = os.fstat(handle.fileno())
    require(len(value) == before.st_size <= maximum
            and (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
                (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
            "provider bytes changed during identity check")
    return value, before


def _asset(path, size):
    """Hash binary assets without loading an executable into Python memory."""
    path = Path(path).absolute()
    require(path == path.resolve(), "linked provider file or parent")
    with _open_ordinary(path) as handle:
        before = os.fstat(handle.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size == size,
                "provider asset must have its exact ordinary-file size")
        total, prefix, digest = 0, b"", sha256()
        while True:
            block = handle.read(min(131072, size - total + 1))
            if not block:
                break
            if not prefix:
                prefix = block[:4]
            total += len(block)
            require(total <= size, "provider asset grew during identity check")
            digest.update(block)
        after = os.fstat(handle.fileno())
    require(total == size and (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
            (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
            "provider asset changed during identity check")
    return digest.hexdigest(), prefix, before


def verify_installation(root, expected):
    require(type(expected) is InstallationExpectation, "receiver-owned installation expectation required")
    root = Path(root).absolute()
    require(root.is_dir() and root == root.resolve(), "provider installation is absent or linked")
    raw, _ = _read(root / MANIFEST, 1024 * 1024)
    require(sha256(raw).hexdigest() == expected.manifest_sha256, "provider manifest differs from receiver")
    manifest = strict_loads(raw, max_bytes=1024 * 1024)
    require(type(manifest) is dict and set(manifest) == {"format", "sources", "rule_registries", "locks", "components", "files"}
            and manifest["format"] == FORMAT and manifest["sources"] == SOURCES
            and manifest["rule_registries"] == REGISTRY and manifest["locks"] == LOCKS,
            "source, native registry or package-lock identity differs")
    components, assets = manifest["components"], manifest["files"]
    require(type(components) is dict and set(components) == COMPONENTS
            and type(assets) is dict and 0 < len(assets) <= MAX_FILES, "incomplete provider components")
    require(all(type(path) is str and path in assets for path in components.values()),
            "provider component absent from frozen asset inventory")
    total, hashes = 0, {}
    for relative, item in assets.items():
        _relative(relative)
        require(relative != MANIFEST and type(item) is dict and set(item) == {"sha256", "bytes", "kind"}
                and item["kind"] in ("elf", "data", "script")
                and type(item["bytes"]) is int and 0 <= item["bytes"] <= MAX_FILE,
                "invalid provider asset descriptor")
        check_sha(item["sha256"])
        actual, prefix, info = _asset(root / relative, item["bytes"])
        total += item["bytes"]
        require(total <= MAX_TOTAL and actual == item["sha256"],
                "provider asset digest or aggregate byte size differs")
        require(not info.st_mode & 0o6000, "privileged executable modes are outside provider scope")
        if item["kind"] == "elf":
            require(prefix == b"\x7fELF" and info.st_mode & 0o111,
                    "declared runtime image is not an executable ELF")
        hashes[relative] = item["sha256"]
    require(all(assets[components[name]]["kind"] == "elf"
                for name in ("matrix_driver", "rust_verifier", "node", "python")),
            "native executable roles differ")
    observed, stack = set(), [root]
    count = 0
    while stack:
        directory = stack.pop()
        for path in directory.iterdir():
            count += 1
            require(count <= 4 * MAX_FILES and not path.is_symlink(), "linked or excessive provider inventory")
            info = path.lstat()
            if stat.S_ISDIR(info.st_mode):
                stack.append(path)
            else:
                require(stat.S_ISREG(info.st_mode), "special provider asset")
                observed.add(path.relative_to(root).as_posix())
    require(observed == set(assets) | {MANIFEST}, "extra or missing installed provider asset")
    require(_read(root / MANIFEST, 1024 * 1024)[0] == raw, "manifest changed during identity check")
    return {"status": "INSTALLED_ASSET_BYTES_MATCHED_ONLY", "manifest_sha256": expected.manifest_sha256,
            "inventory_sha256": sha256(canonical_bytes(hashes)).hexdigest(), "files": len(hashes),
            "bytes": total, "native_execution_observed": False, "runtime_closure_qualified": False,
            "aggregate_enforcement_qualified": False, "release_authorized": False}


def install_archive(archive, expected, output):
    """Materialize one exact prebuilt archive atomically; do not build or execute."""
    require(type(expected) is InstallationExpectation and expected.archive_sha256 is not None,
            "independently pinned archive and manifest required")
    archive = Path(archive).absolute()
    require(archive == archive.resolve(), "linked provider archive")
    output = Path(output).absolute()
    require(output.parent == output.parent.resolve() and not os.path.lexists(output),
            "fresh unlinked installation destination required")
    with ExitStack() as stack:
        handle = stack.enter_context(_open_ordinary(archive))
        before = os.fstat(handle.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_size <= MAX_TOTAL, "archive exceeds selected budget")
        require(file_digest(handle, "sha256").hexdigest() == expected.archive_sha256,
                "provider archive differs from receiver pin")
        handle.seek(0)
        temp = stack.enter_context(tempfile.TemporaryDirectory(dir=output.parent, prefix=".provider-install-"))
        staged = Path(temp) / "installation"
        staged.mkdir()
        seen, total = set(), 0
        with tarfile.open(fileobj=handle, mode="r:*") as tar:
            for entry in tar:
                require(len(seen) < 4 * MAX_FILES and (entry.isfile() or entry.isdir())
                        and not entry.issym() and not entry.islnk() and not entry.sparse,
                        "special or excessive provider archive members")
                name = entry.name.removesuffix("/") if entry.isdir() else entry.name
                _relative(name)
                require(name not in seen and entry.size <= MAX_FILE and not entry.mode & 0o6000,
                        "duplicate, oversized or privileged archive member")
                seen.add(name)
                target = staged / name
                if entry.isdir():
                    target.mkdir(parents=True, exist_ok=True)
                    continue
                total += entry.size
                require(total <= MAX_TOTAL, "provider archive expands beyond aggregate budget")
                target.parent.mkdir(parents=True, exist_ok=True)
                source = tar.extractfile(entry)
                require(source is not None, "archive member cannot be read")
                with source, target.open("xb") as destination:
                    shutil.copyfileobj(source, destination, length=131072)
                require(target.stat().st_size == entry.size, "truncated archive member")
                target.chmod(0o755 if entry.mode & 0o111 else 0o644)
        after = os.fstat(handle.fileno())
        require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns) ==
                (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
                "archive changed during installation")
        report = verify_installation(staged, expected)
        from ..proof.receiving_execution_v2 import _publish_directory
        _publish_directory(staged, output)
        return report
