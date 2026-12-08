"""Execute one provisioned external scenario and bind its raw evidence to the receiver checkout."""
import argparse
from contextlib import contextmanager
import ctypes
from dataclasses import asdict
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

from verification.integrity.git_objects import GitRepo
from verification.research.assurance_qualification import APP, REGISTRY, ROOT, file_sha, read_registry, require, source


@contextmanager
def stage_evidence(destination):
    """Publish the complete evidence directory once, preserving a concurrent caller's output."""
    if os.path.lexists(destination):
        raise FileExistsError(destination)
    with tempfile.TemporaryDirectory(dir=destination.parent, prefix=".provider-run-") as tmp:
        staged = Path(tmp) / "evidence"
        staged.mkdir()
        yield staged
        # Linux renameat2 with RENAME_NOREPLACE also protects an existing empty directory.
        libc = ctypes.CDLL(None, use_errno=True)
        rename = libc.renameat2
        rename.argtypes = (ctypes.c_int, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p, ctypes.c_uint)
        if rename(-100, os.fsencode(staged), -100, os.fsencode(destination), 1) != 0:
            errno = ctypes.get_errno()
            raise OSError(errno, os.strerror(errno), destination)


def execute(kind, inputs, directory):
    row = next((r for r in read_registry()["external_replays"] if r["kind"] == kind), None)
    require(row is not None, "unknown external scenario")
    keys = ({"v1", "v2"} if kind == "encabulator-native" else
            {"source", "toolchain"} if kind == "ffbbp" else {"source", "toolchain", "host"})
    require(set(inputs) == keys, f"scenario requires exactly {sorted(keys)}")
    directory = directory.absolute()
    require(directory.parent == directory.parent.resolve(), "linked output parent")
    require(not directory.is_relative_to(ROOT), "evidence belongs outside the tracked checkout")
    for path in inputs.values():
        require(not directory.is_relative_to(path.resolve()), "output inside a provider input")
    repo = GitRepo(ROOT)
    try:
        before = source(repo)
        with stage_evidence(directory) as staged:
            if kind == "encabulator-native":
                sys.path.insert(0, str(APP / "src"))
                from research.post_v201.compatibility.encabulator_native import prepare
                from research.post_v201.compatibility.encabulator_qualification import qualify
                with prepare(inputs["v1"], inputs["v2"], staged / "build") as runtime:
                    payload = qualify(runtime)
                raw = staged / "native.json"
                raw.write_text(json.dumps(payload, sort_keys=True) + "\n")
                require([payload["provenance"][k]["commit"] for k in ("v1", "v2")]
                        == [row["sources"][k] for k in ("E1", "E2")], "wrong external arithmetic source")
            else:
                from verification.research.xcomp.provider_replay import replay
                node = shutil.which("node")
                replay(kind, inputs["source"], inputs["toolchain"], staged / "native",
                       inputs.get("host"), Path(node).resolve() if node else None)
                raw = staged / "native/result.json"
                payload = json.loads(raw.read_bytes())
                require(payload["operation"] == kind and payload["source_commit"] in row["sources"].values(),
                        "provider source or operation differs from frozen scope")
            require(before == source(repo), "receiver source changed during remote-provider execution")
            result = {"format": "Permansson.Research.NativeProviderQualification.v1", "kind": kind,
                      "context": asdict(before), "scope_sha256": file_sha(REGISTRY),
                      "authority": row["authority"], "native_result_sha256": file_sha(raw),
                      "evidence_file": raw.relative_to(staged).as_posix(),
                      "independent_acceptance": False, "release_authority": False}
            with (staged / "qualification.json").open("x") as out:
                json.dump(result, out, sort_keys=True)
                out.write("\n")
            return result
    finally:
        repo.close()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("kind", choices=[r["kind"] for r in read_registry()["external_replays"]])
    cli.add_argument("output", type=Path)
    for field in ("v1", "v2", "source", "toolchain", "host"):
        cli.add_argument("--" + field, type=Path)
    args = vars(cli.parse_args())
    kind, directory = args.pop("kind"), args.pop("output")
    result = execute(kind, {k: v for k, v in args.items() if v is not None}, directory)
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
