"""Adversarial v2 artifact/platform controls; no synthetic full qualification."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time
import unittest
import zipfile

from verification.research import unified_installed_qualification as q
from verification.research.locked_test_environment import run_in_locked_environment, run_locked_application_controls
from verification.research.successor_release_candidate import interpreter_identity


class UnifiedInstalledControls(unittest.TestCase):
    def test_expected_failure_is_never_a_completed_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            app = self.package(root)
            (app / 'tests').mkdir()
            (app / 'tests/test_expected.py').write_text(
                'import unittest\nclass Case(unittest.TestCase):\n'
                '    @unittest.expectedFailure\n'
                '    def test_rejected(self): self.fail("synthetic expected failure")\n')
            folder = root / 'execution'
            with self.assertRaisesRegex(ValueError, 'command failed'):
                q.run_suite(sys.executable, app, folder, root)
            progress = json.loads((folder / 'suite.progress.json').read_bytes())
            self.assertEqual(progress['status'], 'COMPLETED_NONPASS')
            self.assertEqual(progress['outcomes'], {'test_expected.Case.test_rejected': 'FAIL'})

    def test_partial_diagnostics_survive_while_command_is_running(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            log, release = root / 'live.log', root / 'release'
            failures = []
            code = ("import os,time,pathlib;os.write(1,b'first diagnostic\\n');"
                    "p=pathlib.Path('release');"
                    "\nwhile not p.exists(): time.sleep(0.01)\n"
                    "os.write(2,b'last diagnostic\\n')")
            def execute():
                try:
                    q.run_bounded([sys.executable, '-I', '-c', code], cwd=root,
                                  timeout=5, log=log)
                except BaseException as exc:
                    failures.append(exc)
            thread = threading.Thread(target=execute)
            thread.start()
            try:
                deadline = time.monotonic() + 3
                while time.monotonic() < deadline:
                    if log.exists() and b'first diagnostic\n' in log.read_bytes():
                        break
                    time.sleep(0.01)
                self.assertEqual(log.read_bytes(), b'first diagnostic\n')
                self.assertTrue(thread.is_alive())
            finally:
                release.touch()
                thread.join(6)
            self.assertFalse(thread.is_alive())
            self.assertEqual(failures, [])
            self.assertEqual(log.read_bytes(), b'first diagnostic\nlast diagnostic\n')

    def test_failed_or_overbudget_command_retains_bounded_diagnostics(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            log = root / 'failure.log'
            with self.assertRaisesRegex(ValueError, 'command failed'):
                q.run_bounded([sys.executable, '-I', '-c',
                               "import os;os.write(2,b'failure reason');raise SystemExit(4)"],
                              cwd=root, log=log)
            self.assertEqual(log.read_bytes(), b'failure reason')
            with self.assertRaisesRegex(ValueError, 'output budget'):
                q.run_bounded([sys.executable, '-I', '-c',
                               "import os;os.write(1,b'x'*100000)"],
                              cwd=root, output_limit=1024, log=log)
            self.assertEqual(log.read_bytes(), b'x'*1024)

    def test_artifact_scope_preserves_exact_historical_gate_and_metadata(self):
        scope = q.decode((q.ROOT / q.SCOPE).read_bytes())
        # v2 deliberately pins the 0.2.0 metadata at PR155. The native 0.3.0
        # release has its own policy; it must not rewrite those pins or make
        # this historical qualifier accept new release bytes. Exercise the
        # original contract against its real Git anchor, then prove that it
        # still rejects the current metadata. This is a local shared clone,
        # with no network fetch and no mutation of the source repository.
        with tempfile.TemporaryDirectory() as tmp:
            historical = Path(tmp) / "historical"
            subprocess.run(["git", "clone", "--quiet", "--shared", "--no-checkout",
                            str(q.ROOT), str(historical)], check=True,
                           capture_output=True)
            subprocess.run(["git", "-C", str(historical), "checkout", "--quiet",
                            "--detach", q.ANCHOR], check=True, capture_output=True)
            q.validate_scope(scope, repo=historical)
            for field in ("legacy_exact_profile_ids", "platforms", "distribution_routes"):
                bad = copy.deepcopy(scope)
                bad[field].pop()
                with self.subTest(field=field), self.assertRaises(ValueError):
                    q.validate_scope(bad, repo=historical)
            bad = copy.deepcopy(scope)
            bad["historical_preservation_sha256"].pop(q.PRESERVATION_PATHS[0])
            with self.assertRaises(ValueError):
                q.validate_scope(bad, repo=historical)
        with self.assertRaisesRegex(ValueError, "historical gate or metadata changed"):
            q.validate_scope(scope)

        # The unchanged PR155 runner calls its own interpreter with
        # "-Im pip --python <installed>". Reproduce that boundary offline.
        if run_in_locked_environment(self, require_pip=True):
            return
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            wheels = root / "wheels"
            wheels.mkdir()
            for lock in ("requirements-build.lock", "requirements-test.lock"):
                (root / lock).write_text("# Empty offline fixture\n")
            builder = q.fresh_environment(sys.executable, root / "builder", root, wheels, builder=True)
            consumer = q.fresh_environment(sys.executable, root / "consumer", root, wheels)
            env = q.safe_environment(wheels)
            q.run_bounded([builder, "-Im", "pip", "--python", consumer, "check"], cwd=root, env=env)
            with self.assertRaisesRegex(ValueError, "No module named pip"):
                q.run_bounded([consumer, "-Im", "pip", "--version"], cwd=root, env=env)

    def test_same_actual_python_minor_cannot_count_twice(self):  # I21.D01
        actual = interpreter_identity(Path(sys.executable))
        with self.assertRaises(ValueError): q.validate_matrix([actual, actual])
        rows = [{"platform": platform, "version": platform.rsplit("-", 1)[1] + ".1", "path": "/synthetic/python"}
                for platform in q.PLATFORMS]
        self.assertEqual(set(q.validate_matrix(rows)), set(q.PLATFORMS))
        rows[-1]["version"] = rows[0]["version"]
        with self.assertRaises(ValueError): q.validate_matrix(rows)

    def test_import_must_be_inside_actual_environment_not_checkout_or_prefix_collision(self):  # I21.D02
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            env, source, collision = root / "venv", root / "source", root / "venv-forged"
            for path in (env, source, collision):
                path.mkdir(); (path / "module.py").write_text("# neutral fixture\n")
            q.verify_package_location(env / "module.py", env, source)
            for path in (source, collision):
                with self.assertRaises(ValueError): q.verify_package_location(path / "module.py", env, source)

    def package(self, root):
        app = root / "application"
        (app / "src/permansson_app/data").mkdir(parents=True)
        (app / "src/permansson_app/__init__.py").write_text('__version__ = "0.2.0"\n')
        (app / "src/permansson_app/data/fixture.json").write_text('{"fixture":"neutral"}\n')
        (app / "pyproject.toml").write_text('[project]\nname = "neutral-fixture"\nversion = "0.2.0"\nrequires-python = ">=3.12,<3.14"\n')
        return app

    def wheel(self, path, app, version, *, omit=False, tamper=False, requires_python=">=3.12,<3.14"):
        with zipfile.ZipFile(path, "w") as archive:
            for item in (app / "src").rglob("*"):
                if item.is_file() and not (omit and item.name == "fixture.json"):
                    raw = item.read_bytes()
                    if tamper and item.name == "fixture.json": raw += b" "
                    archive.writestr(item.relative_to(app / "src").as_posix(), raw)
            archive.writestr("neutral_fixture.dist-info/METADATA",
                             "Metadata-Version: 2.4\nName: neutral-fixture\nVersion: " + version + "\nRequires-Python: " + requires_python + "\n")

    def test_normalized_route_payload_substitution_and_missing_resource_fail(self):  # I21.D03/D04
        if run_in_locked_environment(self):
            return
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); app = self.package(root); version = q.candidate_version("a" * 40)
            q.apply_version_overlay(app, "a" * 40)
            for name, omit, tamper in (("good", False, False), ("missing", True, False), ("different", False, True)):
                wheel = root / (name + ".whl"); self.wheel(wheel, app, version, omit=omit, tamper=tamper)
                if name == "good": self.assertTrue(q.verify_payload(wheel, app, version))
                else:
                    with self.assertRaises(ValueError): q.verify_payload(wheel, app, version)

    def test_metadata_normalized_requires_python_order_is_accepted(self):
        if run_in_locked_environment(self):
            return
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); app = self.package(root); version = "0.2.0"
            wheel = root / "normalized.whl"
            self.wheel(wheel, app, version, requires_python="<3.14,>=3.12")
            self.assertTrue(q.verify_payload(wheel, app, version))

    def test_metadata_python_bounds_cannot_be_dropped_or_widened(self):
        if run_in_locked_environment(self):
            return
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); app = self.package(root); version = "0.2.0"
            for index, value in enumerate((">=3.12", "<3.14", ">=3.11,<3.14", ">=3.12,<3.15", "", "invalid")):
                wheel = root / (str(index) + ".whl")
                self.wheel(wheel, app, version, requires_python=value)
                with self.subTest(requires_python=value), self.assertRaises(ValueError):
                    q.verify_payload(wheel, app, version)

    def test_candidate_metadata_cannot_reuse_release_version_or_change_source(self):  # I20.D06
        self.assertNotEqual(q.candidate_version("a" * 40), q.candidate_version("b" * 40))
        for version in ("0.2.0", "0.3.0", q.candidate_version("b" * 40)):
            with self.assertRaises(ValueError): q.verify_version(version, "a" * 40)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); app = self.package(root)
            before = {p.relative_to(app).as_posix(): q.digest(p) for p in app.rglob("*") if p.is_file()}
            metadata = q.apply_version_overlay(app, "a" * 40)
            q.verify_overlay_files(app, before, metadata)
            self.assertEqual(set(metadata["files"]), set(q.OVERLAY_FILES))
            (app / "src/permansson_app/data/fixture.json").write_text("{}")
            with self.assertRaises(ValueError): q.verify_overlay_files(app, before, metadata)
        with self.assertRaisesRegex(ValueError, "may not edit"):
            q.apply_version_overlay(q.ROOT / q.APP_REL, "a" * 40)

    def test_dirty_source_is_rejected_without_falling_back_to_head(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def git(*args):
                return subprocess.check_output(["git", "-C", root, *args], stderr=subprocess.DEVNULL).decode().strip()
            git("init", "-q"); git("config", "user.name", "Synthetic Control"); git("config", "user.email", "fixture@example.invalid")
            (root / "source").write_text("one"); git("add", "."); git("commit", "-qm", "neutral fixture")
            head, tree = git("rev-parse", "HEAD"), git("rev-parse", "HEAD^{tree}")
            (root / "source").write_text("two")
            with self.assertRaisesRegex(ValueError, "whole candidate checkout must be clean"):
                q.source_identity(root, head, tree)

    def literal(self):
        request = json.dumps({"format": "Permansson.App.SuccessorCandidateRequest.v2", "profile": "neutral", "mode": "receiving_source", "subject": {}}).encode()
        receipt = {"format": "Permansson.App.SuccessorCandidateReceipt.v2", "profile": "neutral", "mode": "receiving_source",
                   "request_bytes_sha256": q.sha(request), "generated_source": "-- synthetic source\n",
                   "generated_source_sha256": q.sha(b"-- synthetic source\n"),
                   "authority": {key: False for key in ("release_authorized", "production_qualified", "independent_acceptance", "origin_authenticated", "empirical_identification")},
                   "status": {"lean_execution": "NOT_EXECUTED"}}
        return request, receipt

    def test_receipt_and_generated_proof_cannot_borrow_another_request(self):  # I21.D05
        request, receipt = self.literal(); raw = json.dumps(receipt).encode()
        literal = q.verify_literal_replay(request, raw, raw)
        with self.assertRaises(ValueError): q.verify_literal_replay(request + b" ", raw, raw)
        receipt["generated_source"] += "-- altered\n"; bad = json.dumps(receipt).encode()
        with self.assertRaises(ValueError): q.verify_literal_replay(request, bad, bad)
        report = {"status": "LOCAL_COMPILER_OBSERVED_REVIEW_REQUIRED", "subject_sha256": "a" * 64,
                  "goal_sha256": literal["generated_source_sha256"],
                  "source": {"source_commit": "b" * 40, "source_tree": "c" * 40, "compiler_executable_sha256": "d" * 64},
                  "aggregate_enforcement_qualified": False, "hosted_run_authenticated": False,
                  "application_release_authorized": False, "independent_math_certification": False}
        q.verify_receiving_binding(report, literal, head="b" * 40, tree="c" * 40, subject_sha256="a" * 64, compiler_sha256="d" * 64)
        report["goal_sha256"] = "e" * 64
        with self.assertRaises(ValueError):
            q.verify_receiving_binding(report, literal, head="b" * 40, tree="c" * 40, subject_sha256="a" * 64, compiler_sha256="d" * 64)
        # Run the actual application methods with their own fresh locked
        # interpreters. Research imports must never become application inputs.
        run_locked_application_controls()

    def test_combined_output_wall_and_original_group_children_are_bounded(self):  # I21.D06
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with self.assertRaisesRegex(ValueError, "output budget"):
                q.run_bounded([sys.executable, "-I", "-c", "import os;os.write(1,b'x'*100000);os.write(2,b'y'*100000)"],
                              cwd=root, output_limit=1024)
            with self.assertRaisesRegex(ValueError, "wall budget"):
                q.run_bounded([sys.executable, "-I", "-c", "import time;time.sleep(10)"], cwd=root, timeout=0.1)
            code = "import subprocess,sys; p=subprocess.Popen([sys.executable,'-I','-c','import time;time.sleep(30)']); print(p.pid,flush=True)"
            raw = q.run_bounded([sys.executable, "-I", "-c", code], cwd=root, timeout=3)
            pid = int(raw.strip())
            def gone_or_zombie(state):
                # A child can be reaped between stat existence and opening.
                # A single read handles that race without ignoring other I/O errors.
                try:
                    raw = state.read_bytes()
                except (FileNotFoundError, ProcessLookupError):
                    return True
                _, separator, fields = raw.rpartition(b") ")
                if not separator or not fields.split():
                    raise ValueError("malformed process stat")
                return fields.split()[0] == b"Z"

            # Exercise both reaping and names containing spaces/parentheses.
            fixture = root / "proc-stat"
            self.assertTrue(gone_or_zombie(fixture))
            fixture.write_bytes(b"123 (worker ) with spaces) S 1 2")
            self.assertFalse(gone_or_zombie(fixture))
            fixture.write_bytes(b"123 (worker ) with spaces) Z 1 2")
            self.assertTrue(gone_or_zombie(fixture))
            from unittest.mock import patch
            with patch.object(Path, "read_bytes", side_effect=FileNotFoundError):
                self.assertTrue(gone_or_zombie(fixture))
            with patch.object(Path, "read_bytes", side_effect=PermissionError):
                with self.assertRaises(PermissionError):
                    gone_or_zombie(fixture)
            state = Path(f"/proc/{pid}/stat")
            for _ in range(50):
                if gone_or_zombie(state):
                    break
                time.sleep(0.01)
            self.assertTrue(gone_or_zombie(state))
        # This control deliberately does not claim containment of setsid escapes.

    def test_unqualified_platform_or_aggregate_support_cannot_be_promoted(self):  # I21.D07
        matrix = q.decode((q.ROOT / q.MATRIX).read_bytes()); q.validate_platform_matrix(matrix)
        for key, value in (("id", "windows-x86_64-cpython-3.13"), ("status", "SUPPORTED"),
                           ("aggregate_external_process_execution", True), ("production_qualified", True)):
            bad = copy.deepcopy(matrix); bad["selected_platforms"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError): q.validate_platform_matrix(bad)

    def test_suite_cannot_hide_a_method_count_skip_or_version_change(self):
        ids = q.decode((q.ROOT / q.AREA / "qualification_scope.v2.json").read_bytes())["test_methods"]["application"]
        tested = set(ids) - {q.VERSION_TEST}
        method = min(tested - q.SOURCE_ONLY_METHODS)
        source = {"discovered": ids, "excluded": [], "outcomes": dict.fromkeys(ids, "PASS"),
                  "loader_errors": [], "ran": len(ids)}
        installed = {"discovered": list(reversed(ids)), "excluded": [q.VERSION_TEST],
                     "outcomes": dict.fromkeys(tested, "PASS"), "loader_errors": [], "ran": len(tested)}
        q.validate_suite(source, installed)
        for change in ("same_count_different_method", "unknown_skip", "omit_version_contract", "wrong_count", "duplicate"):
            bad = copy.deepcopy(installed)
            if change == "same_count_different_method":
                bad["outcomes"]["test_other.Control.test_two"] = bad["outcomes"].pop(method)
            if change == "unknown_skip": bad["outcomes"][method] = "SKIPPED"
            if change == "omit_version_contract": bad["excluded"] = []
            if change == "wrong_count": bad["ran"] -= 1
            if change == "duplicate": bad["discovered"].append(method)
            with self.subTest(change=change), self.assertRaises(ValueError): q.validate_suite(source, bad)
        for record in (source, installed):
            record["discovered"].remove(method)
            del record["outcomes"][method]
            record["ran"] -= 1
        with self.assertRaisesRegex(ValueError, "missing, duplicated or substituted"):
            q.validate_suite(source, installed)


if __name__ == "__main__": unittest.main()
