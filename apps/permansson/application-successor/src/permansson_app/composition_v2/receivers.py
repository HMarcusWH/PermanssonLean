"""Verify the complete immutable native source capsule before importing it."""
from contextlib import contextmanager
from hashlib import sha256
from importlib import resources
import os
from pathlib import Path
import sys
import tempfile

from ..strict_json import strict_loads
from .source_pins import BUNDLE_SHA256, PINNED

BUNDLE_FORMAT = "Permansson.App.NativeGraphSourceBundle.v2"
MAX_BUNDLE_BYTES = 256 * 1024


def verified_sources():
    resource = resources.files("permansson_app").joinpath("data", "native_graph_sources.v2.json")
    with resource.open("rb") as stream:
        raw = stream.read(MAX_BUNDLE_BYTES + 1)
    if len(raw) > MAX_BUNDLE_BYTES or sha256(raw).hexdigest() != BUNDLE_SHA256:
        raise ValueError("native graph capsule differs from receiver-owned digest")
    obj = strict_loads(raw, max_bytes=MAX_BUNDLE_BYTES)
    if (type(obj) is not dict or set(obj) != {"format", "sources"}
            or obj["format"] != BUNDLE_FORMAT or type(obj["sources"]) is not dict
            or set(obj["sources"]) != set(PINNED)):
        raise ValueError("native graph capsule has a different source closure")
    result = {}
    for path, digest in PINNED.items():
        source = obj["sources"][path]
        if type(source) is not str or sha256(source.encode("utf-8")).hexdigest() != digest:
            raise ValueError("native graph source differs: " + path)
        result[path] = source.encode("utf-8")
    return result


@contextmanager
def source_boundary():
    # A prior import would let sys.modules bypass the exact verified capsule.
    if any(n == "verification" or n.startswith("verification.") for n in sys.modules):
        raise ValueError("ambient research modules are outside the installed native graph boundary")
    sources = verified_sources()
    with tempfile.TemporaryDirectory(prefix="permansson-native-graph-") as directory:
        root = Path(directory)
        directories = {root}
        for name, raw in sources.items():
            target = root / name  # all names belong to PINNED, never caller input
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                stream.write(raw)
            os.chmod(target, 0o400)
            directories.update(p for p in target.parents if p == root or root in p.parents)
        for path in sorted(directories, key=lambda p: len(p.parts), reverse=True):
            os.chmod(path, 0o500)
        sys.path.insert(0, str(root))
        try:
            yield root
        finally:
            sys.path.remove(str(root))
            for path in sorted(directories, key=lambda p: len(p.parts)):
                os.chmod(path, 0o700)
