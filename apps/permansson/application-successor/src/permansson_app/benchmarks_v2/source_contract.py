"""Receiver-owned, fixed packaged sources for the original X1 and AE candidates.

No caller-supplied path, archive member or executable is admitted. Every byte
is checked against the existing fixed source closure before it is materialized
inside a new private directory. The old checkout-backed route remains separate.
"""
from contextlib import contextmanager
from hashlib import sha256
from importlib import resources
import os
from pathlib import Path
import tempfile

from ..benchmark_sources import PINNED
from ..strict_json import strict_loads

BUNDLE_FORMAT = "Permansson.App.BenchmarkSourceBundle.v2"
BUNDLE_NAME = "benchmark_sources.v2.json"
BUNDLE_SHA256 = "1e7f93ee86e5802c43e6840ab322b7cccb32985497a7deeaccc901fd00867cdd"
MAX_BUNDLE_BYTES = 256 * 1024


def verified_bundle():
    """Read only the fixed installed resource and verify all fifteen sources."""
    resource = resources.files("permansson_app").joinpath("data", BUNDLE_NAME)
    with resource.open("rb") as stream:
        raw = stream.read(MAX_BUNDLE_BYTES + 1)
    if len(raw) > MAX_BUNDLE_BYTES or sha256(raw).hexdigest() != BUNDLE_SHA256:
        raise ValueError("packaged benchmark resource differs from receiver-owned digest")
    bundle = strict_loads(raw, max_bytes=MAX_BUNDLE_BYTES)
    if (type(bundle) is not dict or set(bundle) != {"format", "sources"}
            or bundle["format"] != BUNDLE_FORMAT
            or type(bundle["sources"]) is not dict or set(bundle["sources"]) != set(PINNED)):
        raise ValueError("packaged benchmark closure is incomplete or contains foreign sources")
    result = {}
    for name, digest in PINNED.items():
        source = bundle["sources"][name]
        if type(source) is not str:
            raise ValueError("packaged source must be exact UTF-8 text")
        data = source.encode("utf-8")
        if sha256(data).hexdigest() != digest:
            raise ValueError("packaged benchmark source differs: " + name)
        result[name] = data
    return result


@contextmanager
def staged_sources():
    """Expose verified read-only files in a receiver-created temporary root."""
    sources = verified_bundle()
    with tempfile.TemporaryDirectory(prefix="permansson-packaged-benchmark-") as directory:
        root = Path(directory)
        directories = {root}
        for name, data in sources.items():
            # Names come from the receiver's immutable PINNED closure.
            target = root / name
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                stream.write(data)
            os.chmod(target, 0o400)
            parent = target.parent
            while parent != root:
                directories.add(parent)
                parent = parent.parent
        for path in sorted(directories, key=lambda p: len(p.parts), reverse=True):
            os.chmod(path, 0o500)
        try:
            yield root
        finally:
            # Restore traversal and removal permissions only for our own tree.
            for path in sorted(directories, key=lambda p: len(p.parts)):
                os.chmod(path, 0o700)
