"""Explicit dependency preparation for the legacy hosted research regression lane.

The frozen Research Lean workflow invokes stdlib unittest directly. Its newer
schema, package and compatibility controls require the *actual* application
dependencies. Prepare an isolated, hash-locked environment only for those
controls. Do not install into the workflow interpreter or alter the active
workflow, application, provider or qualification policies.

Network provisioning is restricted to the existing hosted Research Lean test
lane. An explicitly supplied local wheelhouse is always used offline instead.
Outside that lane missing prerequisites fail closed. No provisioning occurs at
module import or during test discovery; the full qualification runner retains
its separately provisioned offline contract.
"""
from functools import lru_cache
from hashlib import sha1
import importlib.metadata
import importlib.util
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
APP = ROOT / "apps/permansson/application-successor"
LOCKS = {
    "requirements-build.lock": "6f6b2ab462c005ee8e3b9d5452fe92d226fd10dc",
    "requirements-test.lock": "a575a77b95f5583ce265151522d6fc173a1d056d",
    "requirements-runtime.lock": "2406497fa95e403b6963fdf3ac6fefb375522e87",
}
# Exact versions from the verified lock bytes above, not ambient packages.
VERSIONS = {
    "build": "1.3.0",
    "packaging": "26.3",
    "pyproject_hooks": "1.3.3",
    "setuptools": "84.2.1",
    "attrs": "26.1.0",
    "jsonschema": "4.26.0",
    "jsonschema-specifications": "2025.9.1",
    "referencing": "0.37.0",
    "rfc8785": "0.1.4",
    "rpds-py": "2026.9.1",
}
_TEMP = None


def _check_locks():
    for name, expected in LOCKS.items():
        path = APP / name
        if not path.is_file() or path.is_symlink():
            raise ValueError("missing ordinary locked research dependency file: " + name)
        data = path.read_bytes()
        actual = sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if actual != expected:
            raise ValueError("research dependency lock identity changed: " + name)


def _expected_versions():
    versions = dict(VERSIONS)
    if sys.version_info[:2] == (3, 12):
        versions["typing-extensions"] = "4.16.0"
    return versions


def _current_matches(require_pip):
    try:
        return (all(importlib.metadata.version(name) == version
                    for name, version in _expected_versions().items())
                and (not require_pip or importlib.util.find_spec("pip") is not None))
    except importlib.metadata.PackageNotFoundError:
        return False


def _wheelhouse_choice():
    explicit = os.environ.get("PIP_FIND_LINKS")
    if explicit:
        wheelhouse = Path(explicit).resolve(strict=True)
        if not wheelhouse.is_dir() or not all(p.is_file() and not p.is_symlink()
                                              for p in wheelhouse.iterdir()):
            raise ValueError("research test wheelhouse must contain regular files")
        return wheelhouse
    if os.environ.get("PIP_NO_INDEX"):
        raise ValueError("offline research dependency preparation requires an explicit wheelhouse")
    if (os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_WORKFLOW") == "Research Lean"):
        return None
    raise ValueError("install the exact build/test locks or supply a local wheelhouse; "
                     "network provisioning is only enabled in the hosted Research Lean regression")


def _environment(*, wheelhouse=None):
    from verification.research.unified_installed_qualification import safe_environment
    env = safe_environment(wheelhouse)
    env["PERMANSSON_LOCKED_TEST_CHILD"] = "1"
    return env


@lru_cache(maxsize=1)
def _provision():
    global _TEMP
    from verification.research.unified_installed_qualification import run_bounded
    selected = _wheelhouse_choice()
    temporary = tempfile.TemporaryDirectory(prefix="permansson-locked-research-tests-")
    folder = Path(temporary.name).resolve()
    if folder == ROOT or ROOT in folder.parents:
        temporary.cleanup()
        raise ValueError("test dependencies must live outside the source checkout")
    try:
        env = _environment()
        run_bounded([sys.executable, "-I", "-B", "-m", "venv", folder / "venv"],
                    cwd=folder, env=env, timeout=180)
        python = folder / "venv/bin/python"
        pip = [python, "-I", "-B", "-m", "pip", "--isolated",
               "--disable-pip-version-check", "--no-input", "--no-cache-dir"]
        locks = ["-r", APP / "requirements-build.lock", "-r", APP / "requirements-test.lock"]
        if selected is None:
            selected = folder / "wheelhouse"
            selected.mkdir()
            online = dict(env)
            del online["PIP_NO_INDEX"]
            print("Research regression: provisioning hash-locked wheels from PyPI before isolated tests",
                  flush=True)
            run_bounded(pip + ["download", "--index-url", "https://pypi.org/simple",
                               "--only-binary=:all:", "--require-hashes", "--dest", selected,
                               *locks], cwd=folder, env=online, timeout=600)
        else:
            print("Research regression: using the explicit offline wheelhouse", flush=True)
        offline = _environment(wheelhouse=selected)
        run_bounded(pip + ["install", "--no-index", "--find-links", selected,
                           "--only-binary=:all:", "--require-hashes", *locks],
                    cwd=folder, env=offline, timeout=600)
        run_bounded(pip + ["check"], cwd=folder, env=offline, timeout=60)
        # Recheck the actual selected interpreter and versions, with the
        # receiver's own pinned expectations, before running any test.
        probe = ("import importlib.metadata as m, json, sys; "
                 "want=json.loads(sys.argv[1]); "
                 "assert all(m.version(k)==v for k,v in want.items()), 'dependency pin mismatch'; "
                 "import jsonschema, packaging, setuptools; "
                 "print(sys.version)")
        import json
        identity = run_bounded([python, "-I", "-B", "-c", probe,
                                json.dumps(_expected_versions(), sort_keys=True)],
                               cwd=folder, env=offline, timeout=60)
        _check_locks()
        print("Research regression: locked interpreter " + identity.decode().strip(), flush=True)
        _TEMP = temporary  # Keep the environment alive for all selected methods.
        return python
    except BaseException:
        temporary.cleanup()
        raise


def locked_test_python(*, require_pip=False):
    """Select a genuinely provisioned interpreter; never accept missing imports."""
    _check_locks()
    if (sys.platform != "linux" or sys.implementation.name != "cpython"
            or sys.version_info[:2] not in ((3, 12), (3, 13))):
        raise ValueError("locked research regression requires Linux CPython 3.12 or 3.13")
    if _current_matches(require_pip):
        return Path(sys.executable).absolute()
    if os.environ.get("PERMANSSON_LOCKED_TEST_CHILD") == "1":
        raise ValueError("isolated research test interpreter is missing its exact dependencies")
    return _provision()


# A selected test is actually executed once in the isolated interpreter. Its
# original identity, source file, positive/negative controls and skip/failure
# status remain authoritative. There is no substitute synthetic PASS.
_SELECTED = """
import pathlib, sys, unittest
root, path, name, *selection = sys.argv[1:]
sys.path[:0] = [root, str(pathlib.Path(path).parent)]
if selection:
    if selection != ["application"]:
        raise RuntimeError("unknown selected test source boundary")
    if any(n == "verification" or n.startswith("verification.") for n in sys.modules):
        raise RuntimeError("application control started with ambient research modules")
    import permansson_app
    expected = pathlib.Path(root).resolve() / "permansson_app/__init__.py"
    if pathlib.Path(permansson_app.__file__).resolve() != expected:
        raise RuntimeError("selected application package source changed")
loader = unittest.TestLoader()
suite = loader.loadTestsFromName(name)
def flatten(value):
    for item in value:
        if isinstance(item, unittest.TestSuite):
            yield from flatten(item)
        else:
            yield item
tests = list(flatten(suite))
if (loader.errors or len(tests) != 1 or tests[0].id() != name
        or type(tests[0]).__name__ == '_FailedTest'):
    raise RuntimeError('exact selected research test did not load: ' + repr(loader.errors))
module = sys.modules[type(tests[0]).__module__]
if pathlib.Path(module.__file__).resolve() != pathlib.Path(path).resolve():
    raise RuntimeError('selected research test source changed')
result = unittest.TextTestRunner(verbosity=2).run(unittest.TestSuite(tests))
if (not result.wasSuccessful() or result.testsRun != 1 or result.skipped
        or result.expectedFailures or result.unexpectedSuccesses):
    raise SystemExit(1)
"""


def run_in_locked_environment(case, *, require_pip=False):
    """True only after real execution of the same selected test in the child."""
    python = locked_test_python(require_pip=require_pip)
    if python == Path(sys.executable).absolute():
        return False
    if not isinstance(case, unittest.TestCase):
        raise ValueError("a concrete research test case is required")
    module = sys.modules[type(case).__module__]
    path = Path(module.__file__).resolve(strict=True)
    if path.parent != ROOT / "verification/research":
        raise ValueError("dependency replay is restricted to registered research test files")
    from verification.research.unified_installed_qualification import run_bounded
    out = run_bounded([python, "-I", "-B", "-c", _SELECTED, ROOT, path, case.id()],
                      cwd=ROOT, env=_environment(), timeout=600)
    print(out.decode(errors="replace"), end="", flush=True)
    return True


def run_locked_application_controls():
    """Execute the two fixed application methods outside the research process.

    Do not load application tests or their source capsules into the research
    interpreter. Use the same exact-method checks as the research child and
    restrict its initial import roots to the selected application package and
    test directory. Each test has its own new interpreter and working directory.
    """
    from verification.research.unified_installed_qualification import run_bounded
    python = locked_test_python()
    methods = (
        "test_successor_dispatch_v2.SuccessorDispatchV2Tests.test_packaged_request_schema_checks_every_fixed_case",
        "test_identified_set_receiving_v2.IdentifiedSetReceivingV2Tests.test_complete_cartesian_model_start_table_and_opposite_signs",
    )
    env = _environment()
    env.pop("PERMANSSON_SOURCE_ROOT", None)
    for name in methods:
        path = APP / "tests" / (name.split(".")[0] + ".py")
        if not path.is_file() or path.is_symlink() or path.resolve().parent != (APP / "tests").resolve():
            raise ValueError("selected application test source missing or linked: " + name)
        with tempfile.TemporaryDirectory(prefix="permansson-selected-app-test-") as folder:
            work = Path(folder).resolve()
            if work == ROOT or ROOT in work.parents:
                raise ValueError("application test work directory must be outside source")
            log = work / "test.log"
            try:
                output = run_bounded([python, "-I", "-B", "-c", _SELECTED,
                                      APP / "src", path, name, "application"],
                                     cwd=work, env=env, timeout=600, log=log)
            except Exception:
                # The bounded process helper includes only the tail on error.
                # Preserve the actual named test/subtest diagnostics in CI.
                if log.is_file():
                    print(log.read_text(encoding="utf-8", errors="replace")[-65536:],
                          end="", flush=True)
                raise
            print(output.decode(errors="replace"), end="", flush=True)
