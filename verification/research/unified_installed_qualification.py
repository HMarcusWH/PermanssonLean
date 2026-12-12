"""Offline installed qualification for the opt-in v2 candidate.

Historical qualification runs unchanged on the exact PR155 source. Enlarged
candidate distributions are built from clean Git object bytes in a separate
version overlay. All pip operations use an explicitly provisioned wheelhouse,
--no-index and hash-locked dependencies. No release or workflow is activated.

The selected native single-worker lane can be exercised here. Aggregate
external-provider execution remains disabled until its real kernel/lifetime
qualification exists; passing Python accounting tests does not clear it.
"""
from __future__ import annotations

import argparse
from contextlib import nullcontext
import email
import hashlib
import io
import json
import os
from pathlib import Path
import re
import selectors
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
import zipfile

ROOT = Path(__file__).resolve().parents[2]
APP_REL = "apps/permansson/application-successor"
AREA = "research/post_v201/unified_integration/"
SCOPE = AREA + "artifact_scope.v2.json"
MATRIX = AREA + "platform_matrix.v2.json"
ANCHOR = "5d15113348be61000e2bf764a3eaf1fd88c10099"
ANCHOR_TREE = "b497c01599a45013812a6135de582a48da37556f"
PLATFORMS = ("linux-x86_64-cpython-3.12", "linux-x86_64-cpython-3.13")
ROUTES = ("builder_wheel", "normalized_sdist_wheel")
VERSION_PREFIX = "0.3.0.dev20261209+g"
ACTIVE_VERSION = "0.2.0"
VERSION_TEST = "test_packaging_metadata.PackagingMetadataTests.test_version_and_description_do_not_overstate"
EXAMPLES = "data/successor_candidate_examples.v2.json"
REGISTRY = "data/successor_candidate_registry.v2.json"
OVERLAY_FILES = ("pyproject.toml", "src/permansson_app/__init__.py")
PRESERVATION_PATHS = (
    APP_REL + "/pyproject.toml", APP_REL + "/src/permansson_app/__init__.py",
    APP_REL + "/requirements-build.lock", APP_REL + "/requirements-runtime.lock", APP_REL + "/requirements-test.lock",
    APP_REL + "/scripts/build_distributions.py", APP_REL + "/src/permansson_app/data/capabilities.json",
    APP_REL + "/src/permansson_app/data/claim_registry.json",
    APP_REL + "/src/permansson_app/data/acceptance_policy.successor_numeric.v1.json",
    "verification/application_successor/release_gate.py", "verification/application_successor/check_installed_package.py",
    "verification/research/successor_release_candidate.py", "research/post_v201/next_integration/successor_release_candidate.v1.json",
    "verification/research/next_integration_installed.py", "verification/research/next_integration_replay.py",
)
SOURCE_ONLY_METHODS = {
    "test_build_distributions.BuildToolTests.test_two_builds_are_byte_identical",
    "test_end_to_end_script.EndToEndScriptTests.test_source_tree_app_is_not_accepted_as_installed",
    *("test_inventory.InventoryTests." + suffix for suffix in (
        "test_manifest_passes_its_inventory_check", "test_numeric_key_spread_record_rejected",
        "test_historical_planning_counts_are_frozen", "test_historical_record_cannot_become_evidence",
        "test_tracked_row_cannot_claim_ci_evidence", "test_tracked_file_without_row_detected",
        "test_absent_row_needs_a_valid_disposition", "test_tracked_row_cannot_claim_an_absent_disposition",
        "test_dangling_supersession_and_related_files_rejected", "test_only_build_products_may_be_excluded_as_generated",
        "test_stale_current_inventory_detected", "test_vendored_fixtures_keep_their_upstream_digests", "test_command_line_check")),
}
AUTHORITY = {"release_authorized": False, "production_qualified": False,
             "active_registry_change": False, "independent_acceptance": False,
             "origin_authenticated": False, "external_process_provider_admission": False}


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def decode(raw):
    from verification.research.historical_case_dossier_v2 import read_json
    return read_json(raw)


def safe_environment(wheelhouse=None, source_root=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "PIP_", "GIT_"))}
    env.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1", PIP_NO_INDEX="1",
               PIP_CONFIG_FILE=os.devnull, PIP_DISABLE_PIP_VERSION_CHECK="1", PIP_NO_INPUT="1")
    if wheelhouse is not None:
        env["PIP_FIND_LINKS"] = str(Path(wheelhouse).resolve(strict=True))
    if source_root is not None:
        env["PERMANSSON_SOURCE_ROOT"] = str(source_root)
    return env


def run_bounded(command, *, cwd, env=None, timeout=600, output_limit=16_777_216, log=None):
    """Bound trusted build/test command wall time and combined stdout/stderr.

    This is process-group cleanup for receiver-owned commands, not admission of
    arbitrary provider executables or a claim that detached descendants cannot
    escape. The aggregate backend stays disabled independently of this helper.
    """
    need(sys.platform == "linux" and type(timeout) in (int, float) and 0 < timeout <= 14400,
         "unsupported command profile")
    need(type(output_limit) is int and 0 < output_limit <= 134_217_728, "invalid output budget")
    output = bytearray()
    # Persist bounded diagnostics while the command is still alive.  In
    # particular, a host interruption must not erase the only explanation of
    # an already observed suite failure.  These bytes are an incomplete log
    # until the caller records the command's actual exit status.
    log_stream = Path(log).open("wb") if log is not None else nullcontext(None)
    with log_stream as live_log, selectors.DefaultSelector() as selector:
        process = subprocess.Popen([str(x) for x in command], cwd=cwd,
                                   env=env or safe_environment(), stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, start_new_session=True, close_fds=True)
        deadline = time.monotonic() + timeout
        try:
            selector.register(process.stdout, selectors.EVENT_READ)
            while selector.get_map():
                left = deadline - time.monotonic()
                need(left > 0, "command exceeded wall budget")
                events = selector.select(min(left, 0.1))
                for key, _ in events:
                    chunk = os.read(key.fd, min(65536, output_limit - len(output) + 1))
                    if not chunk:
                        selector.unregister(key.fileobj)
                    else:
                        output.extend(chunk)
                        if live_log is not None:
                            remaining = max(0, output_limit - live_log.tell())
                            live_log.write(chunk[:remaining])
                            live_log.flush()
                        need(len(output) <= output_limit, "command exceeded combined output budget")
                if process.poll() is not None:
                    # A completed leader may have left writers in the group.
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
            code = process.wait(timeout=max(0.01, deadline - time.monotonic()))
        finally:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait(timeout=10)
            process.stdout.close()
    need(code == 0, "receiver-owned command failed: " + bytes(output[-2000:]).decode(errors="replace"))
    return bytes(output)


def git(repo, *args):
    return run_bounded(["git", "--no-replace-objects", "-C", repo, *args], cwd=repo,
                       timeout=120, output_limit=134_217_728)


def source_identity(repo, head, tree, *, historical=False):
    need(all(type(x) is str and re.fullmatch(r"[0-9a-f]{40}", x) for x in (head, tree)), "full source IDs required")
    need(git(repo, "rev-parse", "HEAD").decode().strip() == head and
         git(repo, "rev-parse", "HEAD^{tree}").decode().strip() == tree,
         "checked source commit or tree differs")
    need(not git(repo, "status", "--porcelain", "--untracked-files=all").strip(),
         "whole candidate checkout must be clean; dirty-source fallback is forbidden")
    if historical:
        need((head, tree) == (ANCHOR, ANCHOR_TREE), "historical gate requires its exact PR155 anchor")
    else:
        git(repo, "merge-base", "--is-ancestor", ANCHOR, head)
    return {"commit": head, "tree": tree, "clean": True,
            "commit_time": int(git(repo, "show", "-s", "--format=%ct", head).strip())}


def candidate_version(head):
    need(type(head) is str and re.fullmatch(r"[0-9a-f]{40}", head), "version requires full source commit")
    return VERSION_PREFIX + head


def verify_version(version, head):
    need(type(version) is str and version == candidate_version(head) and version != ACTIVE_VERSION,
         "changed candidate bytes cannot use the released version or another source version")


def apply_version_overlay(app, head):
    """Change exactly two metadata fields, only in an isolated source copy."""
    app = Path(app)
    resolved = app.resolve(strict=True)
    need(not resolved.is_relative_to(ROOT.resolve()) and
         not any((parent / ".git").exists() for parent in (resolved, *resolved.parents)),
         "version overlay may not edit an active or historical Git checkout")
    version = candidate_version(head)
    before = {p: (app / p).read_bytes() for p in OVERLAY_FILES}
    project = tomllib.loads(before[OVERLAY_FILES[0]].decode())
    need(project["project"]["version"] == ACTIVE_VERSION, "historical project version changed")
    replacements = {
        OVERLAY_FILES[0]: (b'version = "0.2.0"', ('version = "' + version + '"').encode()),
        OVERLAY_FILES[1]: (b'__version__ = "0.2.0"', ('__version__ = "' + version + '"').encode()),
    }
    record = {}
    for path, (old, new) in replacements.items():
        need(before[path].count(old) == 1, "metadata version location is not unique")
        after = before[path].replace(old, new)
        (app / path).write_bytes(after)
        record[path] = {"source_sha256": sha(before[path]), "overlay_sha256": sha(after)}
    return {"source_version": ACTIVE_VERSION, "candidate_version": version, "files": record,
            "publication_authorized": False}


def verify_overlay_files(app, source_files, metadata):
    files = {p.relative_to(app).as_posix(): digest(p) for p in app.rglob("*") if p.is_file()}
    need(not any(p.is_symlink() for p in app.rglob("*")) and set(files) == set(source_files),
         "overlay adds/removes an unrecorded distribution input")
    need({p for p in files if files[p] != source_files[p]} == set(OVERLAY_FILES),
         "overlay changes more than the two selected version fields")
    need(set(metadata["files"]) == set(OVERLAY_FILES) and
         all(metadata["files"][p] == {"source_sha256": source_files[p], "overlay_sha256": files[p]}
             for p in OVERLAY_FILES), "overlay hashes do not bind original and modified bytes")


def copy_tracked_app(repo, head, destination):
    """Use Git object bytes, excluding all ambient ignored or untracked inputs."""
    from verification.research.successor_release_candidate import safe_parts
    need(not destination.exists(), "overlay destination must be new")
    raw = git(repo, "archive", "--format=tar", head, APP_REL)
    prefixes = tuple(APP_REL.split("/"))
    seen, size, copied = set(), 0, {}
    destination.mkdir()
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as archive:
        for member in archive:
            parts = safe_parts(member.name)
            if len(parts) <= len(prefixes):
                need(member.isdir() and parts == prefixes[:len(parts)], "foreign archive root")
                continue
            need(parts[:len(prefixes)] == prefixes and (member.isdir() or member.isfile()),
                 "foreign path or symlink in tracked package")
            relative = "/".join(parts[len(prefixes):])
            need(relative not in seen and len(seen) < 10000, "duplicate/excessive package members")
            seen.add(relative)
            path = destination / relative
            if member.isdir():
                path.mkdir(parents=True, exist_ok=True)
            else:
                size += member.size
                need(size <= 128 * 1024 * 1024, "package overlay exceeds bound")
                content = archive.extractfile(member).read()
                need(len(content) == member.size, "incomplete package source")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(content)
                path.chmod(member.mode & 0o777)
                copied[relative] = sha(content)
    need("pyproject.toml" in copied and "src/permansson_app/__init__.py" in copied, "incomplete tracked application")
    return copied


def validate_matrix(rows):
    need(type(rows) is list and len(rows) == 2 and
         all(type(r) is dict and type(r.get("platform")) is str for r in rows) and
         {r["platform"] for r in rows} == set(PLATFORMS),
         "two distinct real Linux x86_64 CPython minors are required")
    need(all(type(r.get("path")) is str and type(r.get("version")) is str and
             r["version"].startswith(r["platform"].rsplit("-", 1)[1] + ".") for r in rows),
         "observed interpreter version differs from platform")
    return {r["platform"]: r for r in rows}


def verify_package_location(located, prefix, source_root):
    located, prefix, source_root = (Path(p).resolve() for p in (located, prefix, source_root))
    need(located.is_file() and located.is_relative_to(prefix) and
         not located.is_relative_to(source_root), "package imports source checkout or ambient path")


def same_python_constraints(actual, expected):
    """Setuptools may reorder Requires-Python without changing its bounds."""
    from packaging.specifiers import InvalidSpecifier, SpecifierSet
    if not isinstance(actual, str) or not isinstance(expected, str):
        return False
    try:
        return SpecifierSet(actual) == SpecifierSet(expected)
    except InvalidSpecifier:
        return False


def verify_payload(wheel, app, version):
    from verification.research.successor_release_candidate import wheel_payload
    payload = wheel_payload(wheel)
    expected = {p.relative_to(app / "src").as_posix(): digest(p)
                for p in (app / "src/permansson_app").rglob("*") if p.is_file()}
    actual = {name: pin for name, pin in payload.items() if name.startswith("permansson_app/")}
    need(actual == expected, "wheel payload omits, substitutes or adds a package source/resource")
    need(all(name.startswith("permansson_app/") or ".dist-info/" in name for name in payload),
         "unexpected extra package in wheel")
    meta = [name for name in payload if name.endswith(".dist-info/METADATA")]
    need(len(meta) == 1, "wheel must have exactly one distribution metadata record")
    with zipfile.ZipFile(wheel) as archive:
        metadata = email.message_from_bytes(archive.read(meta[0]))
    project = tomllib.loads((app / "pyproject.toml").read_text())["project"]
    need(metadata["Version"] == version == project["version"] and
         metadata["Name"] == project["name"] and
         same_python_constraints(metadata["Requires-Python"], project["requires-python"]),
         "installed candidate metadata/version differs from overlay")
    return payload


def verify_cases(examples, registry):
    need(type(examples) is dict and set(examples) == {"format", "cases"} and
         examples["format"] == "Permansson.App.SuccessorCandidateExamples.v2" and
         type(examples["cases"]) is dict and 1 <= len(examples["cases"]) <= 256,
         "invalid candidate fixture catalog")
    need(registry.get("format") == "Permansson.App.SuccessorCandidateRegistry.v2" and
         registry.get("active_registry_change") is False and registry.get("production_qualified") is False and
         registry.get("external_process_provider_admission") is False, "candidate registry grants authority")
    expected = {(profile, mode) for profile, row in registry["profiles"].items() for mode in row["modes"]}
    actual = set()
    for name, request in examples["cases"].items():
        need(type(name) is str and re.fullmatch(r"[a-z][a-z0-9_]{0,100}", name), "unsafe case ID")
        need(type(request) is dict and set(request) == {"format", "profile", "mode", "subject"} and
             request["format"] == "Permansson.App.SuccessorCandidateRequest.v2", "fixture is not a v2 request")
        need(type(request["profile"]) is str and type(request["mode"]) is str and
             (request["profile"], request["mode"]) in expected, "fixture has an unknown tuple")
        actual.add((request["profile"], request["mode"]))
    need(actual == expected, "candidate fixtures omit a registered profile/mode tuple")
    return examples["cases"]


def verify_literal_replay(request, receipt, checked):
    need(type(request) is bytes and type(receipt) is bytes and receipt == checked,
         "installed receipt changed during independent replay")
    value = decode(receipt)
    request_value = decode(request)
    need(value.get("format") == "Permansson.App.SuccessorCandidateReceipt.v2" and
         request_value.get("format") == "Permansson.App.SuccessorCandidateRequest.v2" and
         value.get("request_bytes_sha256") == sha(request) and
         value.get("profile") == request_value.get("profile") and value.get("mode") == request_value.get("mode"),
         "receipt/proof belongs to another request")
    need(type(value.get("authority")) is dict and set(value["authority"]) == {
        "release_authorized", "production_qualified", "independent_acceptance", "origin_authenticated", "empirical_identification"}
         and all(v is False for v in value["authority"].values()) and
         value["status"]["lean_execution"] == "NOT_EXECUTED", "numeric receipt claims unauthorized proof/authority")
    result = {"request_bytes_sha256": sha(request), "receipt_bytes_sha256": sha(receipt)}
    if "generated_source" in value:
        need(type(value["generated_source"]) is str and
             value["generated_source_sha256"] == sha(value["generated_source"].encode()),
             "generated proof source hash differs")
        result["generated_source_sha256"] = value["generated_source_sha256"]
    return result


def receiving_profile(request):
    return "unified.receiving.v2" if request.get("mode") == "receiving_source" else None


def verify_receiving_binding(report, literal, *, head, tree, subject_sha256, compiler_sha256):
    need(report.get("status") == "LOCAL_COMPILER_OBSERVED_REVIEW_REQUIRED" and
         report.get("subject_sha256") == subject_sha256 and
         report.get("goal_sha256") == literal.get("generated_source_sha256") and
         report.get("source", {}).get("source_commit") == head and
         report["source"].get("source_tree") == tree and
         report["source"].get("compiler_executable_sha256") == compiler_sha256,
         "receiving execution belongs to another request, generated goal, compiler or source")
    need(report.get("aggregate_enforcement_qualified") is False and
         report.get("hosted_run_authenticated") is False and
         report.get("application_release_authorized") is False and
         report.get("independent_math_certification") is False,
         "receiving observation overstates its authority")


def receiving_replays(reference, examples, repo, compiler, compiler_sha256, output, *, head, tree):
    """Replay each registered literal subject once, after all four routes agree.

    Equal emitted bytes allow one subject-specific compiler observation to be
    cited for those identical bytes. It is not reported as four compiler runs.
    Routes without a registered independent replay adapter remain disabled.
    """
    output.mkdir()
    vpy = reference / "venv/bin/python"
    observed = {}
    for name, request in examples["cases"].items():
        if request["mode"] != "receiving_source":
            continue
        profile = receiving_profile(request)
        if profile is None:
            observed[name] = {"status": "GENERATED_SOURCE_ONLY_REPLAY_ADAPTER_NOT_REGISTERED",
                              "execution_admitted": False, "release_authorized": False}
            continue
        folder = output / name
        folder.mkdir()
        req, receipt = reference / (name + ".request"), reference / (name + ".receipt")
        descriptor = folder / "subject.json"
        bind = '''import json,sys
from pathlib import Path
from permansson_app.identity import canonical_bytes
from permansson_app.proof.subject_binding_v2 import subject
request={'raw_utf8':Path(sys.argv[1]).read_bytes().decode('utf-8')};receipt=json.loads(Path(sys.argv[2]).read_bytes())
value={'format':'Permansson.App.ReceivingSubject.v2','profile':sys.argv[3],'request':request,'receipt':receipt}
selected=subject(value)
assert selected.source==Path(sys.argv[4]).read_bytes()
Path(sys.argv[5]).write_bytes(canonical_bytes(value))
print(json.dumps({'subject_sha256':selected.subject_sha256,'goal_sha256':selected.goal_sha256}))'''
        bound = decode(run_bounded([vpy, "-I", "-c", bind, req, receipt, profile,
                                    reference / (name + ".lean"), descriptor], cwd=folder))
        run_bounded([vpy, "-I", "-m", "permansson_app.proof.receiving_execution_v2", descriptor,
                     repo, compiler, folder / "execution", "--head", head, "--tree", tree,
                     "--compiler-sha256", compiler_sha256], cwd=folder, timeout=1800,
                    log=folder / "receiving.log")
        report = decode((folder / "execution/report.json").read_bytes())
        literal = verify_literal_replay((reference / (name + ".request")).read_bytes(),
                                         (reference / (name + ".receipt")).read_bytes(),
                                         (reference / (name + ".checked")).read_bytes())
        verify_receiving_binding(report, literal, head=head, tree=tree,
                                  subject_sha256=bound["subject_sha256"], compiler_sha256=compiler_sha256)
        observed[name] = {"status": report["status"], "registered_profile": profile,
                          "unified_literal": literal, "request_sha256": digest(req),
                          "receipt_sha256": digest(receipt), "subject_sha256": bound["subject_sha256"],
                          "execution_report_sha256": digest(folder / "execution/report.json"),
                          "report": report}
    return observed


def fresh_environment(python, folder, app, wheelhouse, *, builder=False):
    env = safe_environment(wheelhouse)
    # PR155 runs under the builder and calls sys.executable -Im pip --python.
    # Seed only that venv via CPython's offline ensurepip. Consumer venvs
    # continue to use the orchestrator for all installation operations.
    options = [] if builder else ["--without-pip"]
    run_bounded([python, "-I", "-m", "venv", *options, folder], cwd=folder.parent, env=env)
    vpy = folder / "bin/python"
    if builder:
        run_bounded([vpy, "-Im", "pip", "--version"], cwd=folder.parent, env=env)
    locks = [app / "requirements-test.lock", app / "requirements-build.lock"]
    for lock in locks:
        run_bounded([sys.executable, "-I", "-m", "pip", "--python", vpy, "install", "--no-index",
                     "--find-links", wheelhouse, "--only-binary=:all:", "--require-hashes", "-r", lock],
                    cwd=folder.parent, env=env)
    run_bounded([sys.executable, "-I", "-m", "pip", "--python", vpy, "check"], cwd=folder.parent, env=env)
    return vpy


SUITE_RUNNER = r'''
import json,sys,unittest
from pathlib import Path
tests,out,mode,package_root,expected_prefix=sys.argv[1:]
if mode == 'source': sys.path.insert(0,package_root)
import permansson_app
loader=unittest.TestLoader(); suite=loader.discover(tests,top_level_dir=tests)
def flatten(suite):
    for item in suite:
        if isinstance(item,unittest.TestSuite): yield from flatten(item)
        else: yield item
all_tests=list(flatten(suite)); ids=[t.id() for t in all_tests]
excluded={'test_packaging_metadata.PackagingMetadataTests.test_version_and_description_do_not_overstate'} if mode=='installed' else set()
assert len(ids)==len(set(ids)) and excluded<=set(ids)
outcomes={}
def checkpoint(status):
    path=Path(out).with_suffix('.progress.json')
    temporary=path.with_suffix('.tmp')
    temporary.write_text(json.dumps({'status':status,'discovered':ids,
        'excluded':sorted(excluded),'outcomes':outcomes},sort_keys=True,indent=2)+'\n')
    temporary.replace(path)
class Recorder(unittest.TextTestResult):
    def stopTest(self,test):
        super().stopTest(test); checkpoint('RUNNING_INCOMPLETE')
    def addSuccess(self,test): super().addSuccess(test); outcomes[test.id()]='PASS'
    def addFailure(self,test,err): super().addFailure(test,err); outcomes[test.id()]='FAIL'
    def addError(self,test,err): super().addError(test,err); outcomes[test.id()]='ERROR'
    def addSkip(self,test,reason): super().addSkip(test,reason); outcomes[test.id()]='SKIPPED'
    def addExpectedFailure(self,test,err): super().addExpectedFailure(test,err); outcomes[test.id()]='FAIL'
    def addUnexpectedSuccess(self,test): super().addUnexpectedSuccess(test); outcomes[test.id()]='FAIL'
    def addSubTest(self,test,subtest,err):
        super().addSubTest(test,subtest,err)
        if err is not None: outcomes[test.id()]='FAIL'
run=unittest.TestSuite(t for t in all_tests if t.id() not in excluded)
checkpoint('RUNNING_INCOMPLETE')
result=unittest.TextTestRunner(stream=sys.stderr,resultclass=Recorder,verbosity=0).run(run)
origins={n:str(Path(m.__file__).resolve()) for n,m in list(sys.modules.items())
         if (n=='permansson_app' or n.startswith('permansson_app.')) and getattr(m,'__file__',None)}
assert all(Path(p).is_relative_to(Path(expected_prefix).resolve()) for p in origins.values()),origins
data={'discovered':ids,'excluded':sorted(excluded),'ran':result.testsRun,
      'loader_errors':[str(e)[:400] for e in loader.errors],'outcomes':outcomes,'package_origins':origins}
Path(out).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
complete=(not loader.errors and result.testsRun==len(ids)-len(excluded)
          and set(outcomes)==set(ids)-excluded and result.wasSuccessful()
          and all(status in {'PASS','SKIPPED'} for status in outcomes.values()))
checkpoint(('COMPLETED_PASS' if all(status=='PASS' for status in outcomes.values())
            else 'COMPLETED_WITH_SKIPS') if complete else 'COMPLETED_NONPASS')
assert complete
'''


def run_suite(python, app, folder, repo, *, installed_prefix=None):
    folder.mkdir()
    runner, output = folder / "suite_runner.py", folder / "suite.json"
    runner.write_text(SUITE_RUNNER)
    mode = "installed" if installed_prefix else "source"
    prefix = installed_prefix or app / "src"
    run_bounded([python, "-I", "-B", runner, app / "tests", output, mode, app / "src", prefix],
                cwd=folder, env=safe_environment(source_root=repo), timeout=3600,
                log=folder / "suite.log")
    return decode(output.read_bytes())


def validate_suite(source, installed, *, repo=ROOT):
    # Comparing two discoveries alone misses the same omission in both runs.
    # Bind each discovery to the application methods selected at this source.
    from verification.research.unified_integration_qualification import exact_methods
    expected = decode((repo / AREA / "qualification_scope.v2.json").read_bytes())["test_methods"]["application"]
    need(type(source) is dict and type(installed) is dict and not source["excluded"] and
         installed["excluded"] == [VERSION_TEST] and
         not source["loader_errors"] and not installed["loader_errors"], "suite discovery/exclusions differ")
    for record in (source, installed):
        exact_methods(expected, record["discovered"])
        need(type(record.get("ran")) is int and record["ran"] == len(expected) - len(record["excluded"]),
             "suite execution count differs from selected methods")
    need(all(status == "PASS" for status in source["outcomes"].values()),
         "source contract suite has missing, skipped or failing methods")
    need(set(source["outcomes"]) == set(source["discovered"]) and
         set(installed["outcomes"]) == set(installed["discovered"]) - {VERSION_TEST},
         "count-only suite coverage or omitted method")
    skips = [name for name, status in installed["outcomes"].items() if status == "SKIPPED"]
    need(set(skips) <= SOURCE_ONLY_METHODS and
         all(status == "PASS" or (status == "SKIPPED" and name in SOURCE_ONLY_METHODS)
             for name, status in installed["outcomes"].items()), "unqualified installed test outcome")
    return {"source_pass_count": len(source["outcomes"]),
            "installed_pass_count": sum(v == "PASS" for v in installed["outcomes"].values()),
            "source_only_methods": sorted(skips), "historical_version_only_method": VERSION_TEST}


def exercise(python, wheel, app, folder, repo, wheelhouse, version, source_suite, registry, examples):
    folder.mkdir(parents=True)
    vpy = fresh_environment(python, folder / "venv", app, wheelhouse)
    env = safe_environment(wheelhouse, repo)
    run_bounded([sys.executable, "-I", "-m", "pip", "--python", vpy, "install", "--no-index", "--no-deps", wheel], cwd=folder, env=env)
    run_bounded([sys.executable, "-I", "-m", "pip", "--python", vpy, "check"], cwd=folder, env=env)
    probe = '''import json,sys;from pathlib import Path;from importlib.metadata import version;from importlib.resources import files
import permansson_app
from permansson_app.candidate_registry_v2 import registry
from hashlib import sha256
root=Path(permansson_app.__file__).resolve().parent
print(json.dumps({'location':str(root/'__init__.py'),'version':version('permansson-application-successor-recovery'),
'module_version':permansson_app.__version__,'prefix':sys.prefix,'registry':registry(),
'resources':{p.relative_to(root).as_posix():sha256(p.read_bytes()).hexdigest() for p in (root/'data').rglob('*') if p.is_file()},
'examples':json.loads(files('permansson_app').joinpath('data/successor_candidate_examples.v2.json').read_bytes())}))'''
    identity = decode(run_bounded([vpy, "-I", "-c", probe], cwd=folder, env=env))
    verify_package_location(identity["location"], identity["prefix"], repo)
    need(identity["version"] == identity["module_version"] == version and identity["registry"] == registry and
         identity["examples"] == examples, "installed metadata, registry or fixture differs")
    resources = {p.relative_to(app / "src/permansson_app").as_posix(): digest(p)
                 for p in (app / "src/permansson_app/data").rglob("*") if p.is_file()}
    need(identity["resources"] == resources, "installed resources differ from source")
    mirror = folder / "test-mirror"
    shutil.copytree(app, mirror)
    for path in (mirror / "src/permansson_app").rglob("*.py"):
        path.unlink()
    installed_suite = run_suite(vpy, mirror, folder / "suite", repo, installed_prefix=folder / "venv")
    suite_summary = validate_suite(source_suite, installed_suite, repo=repo)
    observed = {}
    for name, request in verify_cases(examples, registry).items():
        req, receipt, checked = (folder / (name + suffix) for suffix in (".request", ".receipt", ".checked"))
        req.write_text(json.dumps(request, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n")
        selector = [vpy, "-I", "-B", "-m", "permansson_app.successor_candidate_v2", req]
        run_bounded([*selector, receipt], cwd=folder, env=env)
        run_bounded([*selector, checked, "--verify", receipt], cwd=folder, env=env)
        observed[name] = verify_literal_replay(req.read_bytes(), receipt.read_bytes(), checked.read_bytes())
        value = decode(receipt.read_bytes())
        if "generated_source" in value:
            (folder / (name + ".lean")).write_text(value["generated_source"], encoding="utf-8")
    return {"interpreter": str(python), "identity": identity, "suite": suite_summary,
            "suite_json_sha256": digest(folder / "suite/suite.json"), "cases": observed}


def historical_qualification(checkout, builder, interpreters, folder, wheelhouse):
    source_identity(checkout, ANCHOR, ANCHOR_TREE, historical=True)
    folder.mkdir()
    app, env = checkout / APP_REL, safe_environment(wheelhouse, checkout)
    # Do not let the current candidate event pretend that the anchor worktree is
    # its actual GitHub checkout. These are explicitly local anchor replays.
    env = {k: v for k, v in env.items() if not k.startswith("GITHUB_")}
    for label in ("one", "two"):
        run_bounded([builder, "-B", app / "scripts/build_distributions.py", "--output", folder / "build" / label,
                     "--python", builder], cwd=checkout, env=env, timeout=1200, log=folder / (label + ".log"))
    for platform, row in interpreters.items():
        run_bounded([row["path"], "-B", checkout / "verification/application_successor/check_installed_package.py",
                     "--repo", checkout, "--build", folder / "build", "--output", folder / platform],
                    cwd=checkout, env=env, timeout=7200, log=folder / (platform + ".log"))
        report = decode((folder / platform / "qualification.json").read_bytes())
        need(report.get("status") == "PASS", "historical full application qualification failed")
    command = [builder, "-B", checkout / "verification/research/successor_release_candidate.py",
               "--head", ANCHOR, "--tree", ANCHOR_TREE, "--output", folder / "pr155"]
    for platform in PLATFORMS:
        command.extend(("--python", interpreters[platform]["path"]))
    run_bounded(command, cwd=checkout, env=env, timeout=14400, log=folder / "pr155.log")
    source_identity(checkout, ANCHOR, ANCHOR_TREE, historical=True)
    return {"status": "LOCAL_EXACT_ANCHOR_EXECUTED_NOT_AUTHENTICATED",
            "commit": ANCHOR, "tree": ANCHOR_TREE,
            "qualification_sha256": digest(folder / "pr155/qualification.json"),
            "release_authorized": False}


def qualify(repo, interpreters, wheelhouse, historical_checkout, output, *, head, tree, compiler, compiler_sha256):
    from verification.research.successor_release_candidate import interpreter_identity, extract_sdist, wheel_payload
    repo, wheelhouse, historical_checkout = (Path(p).resolve(strict=True) for p in (repo, wheelhouse, historical_checkout))
    output = Path(output).parent.resolve(strict=True) / Path(output).name
    need(not output.exists() and not output.is_relative_to(repo) and not output.parent.is_symlink(),
         "qualification output must be new and outside source")
    need(wheelhouse.is_dir() and all(p.is_file() and not p.is_symlink() for p in wheelhouse.iterdir()),
         "wheelhouse must contain preprovisioned regular files")
    source = source_identity(repo, head, tree)
    from verification.research.unified_policy_transition_v2 import capture_producer, export_evidence
    producer = capture_producer(repo, head)
    compiler = Path(compiler).resolve(strict=True)
    need(type(compiler_sha256) is str and re.fullmatch(r"[0-9a-f]{64}", compiler_sha256) and
         compiler.is_file() and compiler.name == "lean" and digest(compiler) == compiler_sha256,
         "receiver-pinned Lean executable is unavailable")
    matrix = validate_matrix([interpreter_identity(Path(p)) for p in interpreters])
    scope_bytes = (repo / SCOPE).read_bytes()
    scope = decode(scope_bytes)
    validate_scope(scope, repo)
    matrix_bytes = (repo / MATRIX).read_bytes()
    validate_platform_matrix(decode(matrix_bytes))
    app = repo / APP_REL
    # Work is retained on failure as literal diagnostics; no PASS receipt is
    # emitted until every mandatory selected step below finishes.
    output.mkdir()
    try:
        builder = fresh_environment(matrix[PLATFORMS[0]]["path"], output / "build-env", app, wheelhouse, builder=True)
        historical = historical_qualification(historical_checkout, builder, matrix, output / "historical", wheelhouse)
        source_suite = run_suite(builder, app, output / "source-suite", repo)
        need(all(v == "PASS" for v in source_suite["outcomes"].values()), "candidate source suite did not fully pass")
        overlay = output / "source-overlay"
        source_files = copy_tracked_app(repo, head, overlay)
        metadata = apply_version_overlay(overlay, head)
        verify_overlay_files(overlay, source_files, metadata)
        version = metadata["candidate_version"]
        builds = []
        env = safe_environment(wheelhouse, repo)
        for label in ("one", "two"):
            destination = output / "build" / label
            run_bounded([builder, "-I", overlay / "scripts/build_distributions.py", "--output", destination,
                         "--python", builder, "--epoch", str(source["commit_time"])], cwd=output, env=env,
                        timeout=1200, log=output / ("build-" + label + ".log"))
            builds.append(decode((destination / "distributions.json").read_bytes()))
        for field in ("wheel", "sdist", "build_tools", "source_date_epoch"):
            need(builds[0][field] == builds[1][field], "repeat candidate build differs: " + field)
        first = output / "build/one"
        wheel, sdist = (first / builds[0][kind]["name"] for kind in ("wheel", "sdist"))
        verify_version(version, head)
        payload = verify_payload(wheel, overlay, version)
        rebuilt = []
        for index in range(2):
            folder = output / ("sdist-rebuild-" + str(index))
            folder.mkdir()
            project = extract_sdist(sdist, folder / "source", builds[0]["sdist"]["sha256"])
            local_env = {**env, "SOURCE_DATE_EPOCH": str(source["commit_time"])}
            run_bounded([builder, "-I", "-m", "build", "--wheel", "--no-isolation", "--outdir", folder / "wheel", project],
                        cwd=folder, env=local_env, timeout=1200, log=folder / "build.log")
            files = list((folder / "wheel").glob("*.whl"))
            need(len(files) == 1, "normalized sdist produced an ambiguous wheel")
            rebuilt.append(files[0])
        need(digest(rebuilt[0]) == digest(rebuilt[1]) and
             wheel_payload(rebuilt[0]) == payload == wheel_payload(rebuilt[1]),
             "normalized sdist wheel is nondeterministic or its full payload differs")
        registry = decode((overlay / "src/permansson_app" / REGISTRY).read_bytes())
        examples = decode((overlay / "src/permansson_app" / EXAMPLES).read_bytes())
        need(registry["profiles"] == scope["candidate_profiles"], "candidate registry differs from explicit policy")
        verify_cases(examples, registry)
        installed, reference = {}, None
        for route, distribution in zip(ROUTES, (wheel, rebuilt[0])):
            installed[route] = {}
            for platform in PLATFORMS:
                observed = exercise(matrix[platform]["path"], distribution, overlay, output / route / platform,
                                    repo, wheelhouse, version, source_suite, registry, examples)
                if reference is None:
                    reference = observed["cases"]
                need(observed["cases"] == reference, "literal candidate outputs differ by distribution or platform")
                installed[route][platform] = observed
        receiving = receiving_replays(output / ROUTES[0] / PLATFORMS[0], examples, repo,
                                       compiler, compiler_sha256, output / "receiving", head=head, tree=tree)
        need(source_identity(repo, head, tree) == source and (repo / SCOPE).read_bytes() == scope_bytes and
             (repo / MATRIX).read_bytes() == matrix_bytes,
             "source or policy changed during qualification")
        report = {"format": "Permansson.UnifiedInstalledQualification.v2",
                  "status": "SELECTED_NATIVE_INSTALLED_EXECUTED_FULL_RELEASE_BLOCKED", "source": source,
                  "policy_sha256": sha(scope_bytes), "platform_matrix_sha256": sha(matrix_bytes), "historical": historical,
                  "version_overlay": metadata, "tracked_application_files_sha256": source_files,
                  "distributions": builds[0], "normalized_sdist_wheel_sha256": digest(rebuilt[0]),
                  "wheel_payload_sha256": sha(json.dumps(payload, sort_keys=True).encode()),
                  "repeat_builds": 2, "repeat_normalized_sdist_builds": 2,
                  "interpreters": matrix, "installed": installed, "receiving": receiving,
                  "receiving_compiler_runs_per_registered_subject": 1, "authority": AUTHORITY,
                  "full_qualification_blockers": ["REAL_AGGREGATE_KERNEL_AND_LIFETIME_QUALIFICATION_NOT_IMPLEMENTED",
                                                  "EXTERNAL_PROVIDER_EXECUTION_NOT_ADMITTED",
                                                  "NEW_RECEIVING_SOURCES_REQUIRE_SEPARATE_REGISTERED_EXECUTION_RECEIPTS",
                                                  "OWNER_AND_INDEPENDENT_SCOPE_REVIEWS_NOT_OBTAINED"],
                  "hosted_execution_authenticated": False}
        (output / "qualification.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        export_evidence(output, producer)
        return report
    except BaseException as exc:
        (output / "failure.json").write_text(json.dumps({"status": "QUALIFICATION_FAILED_OR_BLOCKED",
            "exception_type": type(exc).__name__, "message": str(exc)[:3000], "source": source,
            "authority": AUTHORITY}, indent=2) + "\n")
        raise


def validate_scope(scope, repo=ROOT):
    need(type(scope) is dict and set(scope) == {
        "format", "status", "historical_anchor", "active_version", "version_template", "metadata_overlay_files",
        "distribution_routes", "platforms", "legacy_exact_profile_ids", "historical_preservation_sha256",
        "candidate_profiles", "candidate_example_resource", "candidate_registry_resource", "historical_version_only_test",
        "source_only_installed_skips", "qualification_network", "receiving_execution", "authority", "disabled_tuples"},
        "unexpected artifact policy fields")
    need(scope.get("format") == "Permansson.UnifiedArtifactScope.v2" and
         scope.get("historical_anchor") == {"commit": ANCHOR, "tree": ANCHOR_TREE} and
         scope.get("version_template") == VERSION_PREFIX + "{source_commit}" and
         scope.get("distribution_routes") == list(ROUTES) and scope.get("platforms") == list(PLATFORMS) and
         scope.get("active_version") == ACTIVE_VERSION and scope.get("metadata_overlay_files") == list(OVERLAY_FILES),
         "versioned artifact scope differs")
    need(scope.get("authority") == AUTHORITY and
         all(value is False for value in scope["authority"].values()), "artifact scope grants authority")
    need(scope.get("historical_version_only_test") == VERSION_TEST and
         set(scope.get("source_only_installed_skips", {})) == SOURCE_ONLY_METHODS and
         type(scope.get("legacy_exact_profile_ids")) is list and len(set(scope["legacy_exact_profile_ids"])) == 26,
         "historical full scope was relaxed")
    need(type(scope.get("historical_preservation_sha256")) is dict and
         set(scope["historical_preservation_sha256"]) == set(PRESERVATION_PATHS), "historical preservation pin removed")
    for path, pin in scope["historical_preservation_sha256"].items():
        need(digest(Path(repo) / path) == pin == sha(git(repo, "show", ANCHOR + ":" + path)),
             "historical gate or metadata changed: " + path)
    need(type(scope["candidate_profiles"]) is dict and 1 <= len(scope["candidate_profiles"]) <= 64,
         "invalid candidate profile enumeration")
    for name, profile in scope["candidate_profiles"].items():
        need(type(name) is str and re.fullmatch(r"[a-z][a-z0-9_]{0,80}", name) and
             type(profile) is dict and set(profile) == {"modes", "scope", "provider", "enforcement"} and
             profile["provider"] == "permansson_native" and profile["enforcement"] == "single_worker_no_fork" and
             type(profile["modes"]) is list and profile["modes"] and
             all(type(mode) is str and mode in {"exact_numeric", "conditional_numeric", "interval_numeric", "receiving_source", "data_correspondence", "evidence_only"}
                 for mode in profile["modes"]) and len(set(profile["modes"])) == len(profile["modes"]),
             "unqualified, wildcard or duplicate candidate tuple")
    active = decode((Path(repo) / APP_REL / "src/permansson_app/data/acceptance_policy.successor_numeric.v1.json").read_bytes())
    need(sorted(active["required"]) == scope["legacy_exact_profile_ids"], "legacy 26-profile policy differs")
    return scope


def validate_platform_matrix(matrix):
    need(type(matrix) is dict and matrix.get("format") == "Permansson.UnifiedPlatformMatrix.v2" and
         matrix.get("status") == "CANDIDATE_TARGETS_NOT_EXECUTION_EVIDENCE" and
         matrix.get("release_authorized") is False and
         matrix.get("kernel_qualification") == "BLOCKED_UNIMPLEMENTED_AGGREGATE_BACKEND",
         "platform matrix claims unearned qualification")
    rows = matrix.get("selected_platforms")
    need(type(rows) is list and len(rows) == 2 and {r.get("id") for r in rows} == set(PLATFORMS),
         "unqualified platform was selected")
    for row in rows:
        need(row.get("status") == "REQUIRES_LITERAL_DISTRIBUTION_QUALIFICATION" and
             row.get("os") == "Linux" and row.get("architecture") == "x86_64" and
             row.get("implementation") == "CPython" and row.get("python_minor") == row["id"].rsplit("-", 1)[1] and
             row.get("aggregate_external_process_execution") is False and row.get("production_qualified") is False,
             "platform declared supported without literal execution")
    return matrix


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--python", type=Path, action="append", required=True)
    parser.add_argument("--wheelhouse", type=Path, required=True)
    parser.add_argument("--historical-checkout", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--head", required=True)
    parser.add_argument("--tree", required=True)
    parser.add_argument("--compiler", type=Path, required=True)
    parser.add_argument("--compiler-sha256", required=True)
    args = parser.parse_args()
    report = qualify(args.repo, args.python, args.wheelhouse, args.historical_checkout, args.output,
                     head=args.head, tree=args.tree, compiler=args.compiler, compiler_sha256=args.compiler_sha256)
    print(json.dumps({"status": report["status"], "release_authorized": False}))


if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))
    main()
