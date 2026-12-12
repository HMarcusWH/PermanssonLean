"""Exact scope, observed execution and source-drift controls for I27."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from verification.research import unified_integration_qualification as q


class UnifiedQualificationTests(unittest.TestCase):
    def methods(self):
        return ["test_neutral.Scope.test_source", "test_neutral.Scope.test_result"]

    def record(self):
        return {"format": "Permansson.UnifiedTestMethods.v2", "discovered": self.methods(),
                "outcomes": dict.fromkeys(self.methods(), "PASS"), "errors": []}

    def test_i27_d01_moved_head_and_synthetic_tree_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.DEVNULL).decode().strip()
            git("init", "-q"); git("config", "user.name", "Neutral Scope Control")
            git("config", "user.email", "control@example.invalid")
            (root / "source").write_text("one")
            git("add", "."); git("commit", "-qm", "neutral initial source")
            head, tree = git("rev-parse", "HEAD"), git("rev-parse", "HEAD^{tree}")
            with patch.object(q, "BASE", head):
                self.assertEqual(q.clean_source(root, head, tree), {"commit": head, "tree": tree})
                with self.assertRaisesRegex(ValueError, "differs"):
                    q.clean_source(root, head, "0" * 40)
                (root / "source").write_text("two")
                git("add", "."); git("commit", "-qm", "changed source")
                with self.assertRaisesRegex(ValueError, "differs"):
                    q.clean_source(root, head, tree)

    def test_i27_d02_equal_count_cannot_replace_or_duplicate_a_method(self):
        q.observed_methods(self.methods(), self.record())
        for ids in ([self.methods()[0], "test_wrong.Scope.test_result"],
                    [self.methods()[0]] * 2, self.methods()[:-1]):
            record = self.record(); record["discovered"] = ids
            with self.subTest(ids=ids), self.assertRaises(ValueError):
                q.observed_methods(self.methods(), record)

    def test_hidden_index_flags_and_filtered_working_bytes_cannot_claim_clean_source(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.DEVNULL).decode().strip()
            git("init", "-q"); git("config", "user.name", "Neutral Source Control")
            git("config", "user.email", "control@example.invalid")
            (root / "runtime_input.mjs").write_text("original runtime input")
            git("add", "."); git("commit", "-qm", "neutral executable input")
            head, tree = git("rev-parse", "HEAD"), git("rev-parse", "HEAD^{tree}")
            before = q.source_inventory(root, head)
            self.assertIn("runtime_input.mjs", before)
            git("update-index", "--assume-unchanged", "runtime_input.mjs")
            (root / "runtime_input.mjs").write_text("changed but hidden input")
            self.assertFalse(git("status", "--porcelain"))
            with patch.object(q, "BASE", head), self.assertRaisesRegex(ValueError, "hidden"):
                q.clean_source(root, head, tree)
            with self.assertRaisesRegex(ValueError, "canonical Git blob"):
                q.source_inventory(root, head)

    def test_kernel_records_require_complete_literal_type_universe_and_axiom_inventory(self):
        record = {"module": "PermanssonResearch.Neutral", "theorem": "Neutral.fact", "type": "neutral",
                  "universes": "[]", "axioms": []}
        for field, value in (("type", []), ("universes", []), ("axioms", ""),
                             ("axioms", ["propext", "propext"])):
            changed = {**record, field: value}
            with self.subTest(field=field, value=value), self.assertRaisesRegex(ValueError, "kernel record"):
                q.observed_kernel(["PermanssonResearch.Neutral"], [changed])

    def test_pinned_internal_symbolic_source_links_are_checked_without_blanket_rejection(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"; root.mkdir()
            def git(*args):
                return subprocess.check_output(["git", "-C", str(root), *args], stderr=subprocess.DEVNULL).decode().strip()
            git("init", "-q"); git("config", "user.name", "Neutral Link Control")
            git("config", "user.email", "control@example.invalid")
            (root / "real.txt").write_text("tracked target")
            (root / "alias.txt").symlink_to("real.txt")
            git("add", "."); git("commit", "-qm", "neutral pinned internal link")
            head = git("rev-parse", "HEAD")
            self.assertEqual(set(q.source_inventory(root, head)), {"real.txt", "alias.txt"})
            (root / "alias.txt").unlink()
            outside = Path(tmp) / "outside.txt"; outside.write_text("tracked target")
            (root / "alias.txt").symlink_to(outside)
            with self.assertRaisesRegex(ValueError, "escapes"):
                q.source_inventory(root, head)

    def test_operator_timeout_terminates_ordinary_child_without_claiming_aggregate_enforcement(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            code = ("import subprocess,sys,time; "
                    "p=subprocess.Popen([sys.executable,'-c','import time; time.sleep(60)']); "
                    "print(p.pid,flush=True); time.sleep(60)")
            with patch.object(q, "ROOT", root):
                result = q._command([sys.executable, "-I", "-c", code], root, "timeout", timeout=0.5,
                                    env={"PATH": os.defpath})
            self.assertEqual(result["status"], "TIMEOUT")
            self.assertEqual(result["enforcement"], "OPERATOR_PROCESS_GROUP_CLEANUP_NOT_AGGREGATE_CONTAINMENT")
            child = int((root / "timeout.log").read_text().strip())
            status = Path(f"/proc/{child}/status")
            # wait() reaps the group leader only. The kernel can still be
            # delivering the same SIGKILL to its child when the parent exits.
            deadline = time.monotonic() + 2
            while True:
                try:
                    text = status.read_text()
                except (FileNotFoundError, ProcessLookupError):
                    break
                states = [line for line in text.splitlines() if line.startswith("State:")]
                self.assertEqual(len(states), 1)
                if states[0].split()[1] == "Z":
                    break
                self.assertLess(time.monotonic(), deadline, "child survived cleanup: " + states[0])
                time.sleep(0.01)

    def test_i27_d03_skip_xfail_and_subtest_fail_are_not_pass(self):
        for status in ("SKIPPED", "EXPECTED_FAILURE", "UNEXPECTED_SUCCESS", "FAIL", "ERROR"):
            record = self.record(); record["outcomes"][self.methods()[0]] = status
            with self.subTest(status=status), self.assertRaises(ValueError):
                q.observed_methods(self.methods(), record)
        record = self.record(); record["errors"] = [{"method": self.methods()[0], "traceback": "subtest failure"}]
        with self.assertRaises(ValueError): q.observed_methods(self.methods(), record)
        record = self.record(); record["outcomes"].pop(self.methods()[0])
        with self.assertRaises(ValueError): q.observed_methods(self.methods(), record)

    def test_i27_d04_source_hash_is_not_a_compiled_theorem_record(self):
        # A prebuilt import still needs its transitive selected objects.
        # Only the selected sources are freshly compiled, in dependency order.
        graph = {"A": ["B", "C"], "B": ["Z"], "C": ["B"], "Z": []}
        self.assertEqual(q.selected_build_order(["A", "Z"], graph.__getitem__), ["Z", "A"])
        self.assertEqual(q.selected_build_order(["A", "C", "Z"], graph.__getitem__), ["Z", "C", "A"])
        graph["B"] = ["C"]
        with self.assertRaisesRegex(ValueError, "cyclic"):
            q.selected_build_order(["A", "Z"], graph.__getitem__)

        for value in ([], {"source_sha256": "a" * 64}, "a" * 64):
            with self.assertRaisesRegex(ValueError, "kernel declaration"):
                q.observed_kernel(["PermanssonResearch.Neutral"], value)
        record = {"module": "PermanssonResearch.Neutral", "theorem": "Neutral.fact", "type": "neutral",
                  "universes": "[]", "axioms": ["sorryAx"]}
        with self.assertRaisesRegex(ValueError, "axiom"):
            q.observed_kernel(["PermanssonResearch.Neutral"], [record])
        record["axioms"] = []
        with self.assertRaisesRegex(ValueError, "no elaborated theorem"):
            q.observed_kernel(["PermanssonResearch.Neutral", "PermanssonResearch.Missing"], [record])

        # Preserve the frozen method ID. Exercise the large owner inventory
        # without treating a test double as a compiler observation.
        api = q.historical_kernel_api()
        with tempfile.TemporaryDirectory() as tmp:
            output = Path(tmp)
            modules = [f"PermanssonResearch.Owner{i}" for i in range(137)]
            small = q._kernel_probes(api, modules[:16], output)
            self.assertEqual(len(small), 1)
            self.assertEqual(small[0][1].name, "KernelInventory.lean")
            self.assertTrue(small[0][1].read_text().startswith(api.probe(modules[:16])))
            with self.assertRaisesRegex(ValueError, "excessive"):
                q._kernel_probes(api, [f"M{i}" for i in range(257)], output)
            probes = q._kernel_probes(api, modules, output)
            self.assertEqual(len(probes), 18)
            self.assertEqual([m for owners, _, _ in probes for m in owners], modules)
            for owners, source, pin in probes:
                text = source.read_text()
                self.assertEqual([l[7:] for l in text.splitlines() if l.startswith("import ")],
                                 ["Lean", *modules])
                self.assertIn("let wanted : Array String := #" + json.dumps(owners), text)
                self.assertEqual(q.digest(source), pin)

            def observe(fault=""):
                def compiler(_, args, cwd, env, log):
                    self.assertEqual(args[:3], ["--trust=1", "-j1", "-M4500"])
                    owners = next(o for o, p, _ in probes if p == Path(args[-1]))
                    imports = ["Lean", *modules]
                    lines = [api.PREFIX + json.dumps({**record, "module": m, "theorem": m + ".fact"})
                             for m in owners]
                    if owners == probes[1][0]:
                        if fault == "imports": imports.append("Other")
                        if fault == "dropped": lines.pop()
                        if fault == "foreign": lines[0] = lines[0].replace(owners[0], modules[0])
                        if fault == "exit": return {"exit_code": -25}
                    lines.append(q.IMPORT_PREFIX + json.dumps(imports))
                    log.write_text("\n".join(lines) + "\n")
                    return {"exit_code": 0, "log_sha256": q.digest(log) if fault != "log" else "0" * 64}
                binding = SimpleNamespace(_command=compiler)
                return q._observe_kernel_probes(api, binding, Path("lean"), {}, modules, probes, "discovery")

            names, rows, evidence = observe()
            self.assertEqual(names, ["Lean", *modules])
            self.assertEqual(set(q.observed_kernel(modules, rows)), set(modules))
            self.assertEqual(sum(r["record_count"] for r in evidence["batches"]), len(modules))
            for batch in evidence["batches"]:
                self.assertEqual(q.digest(output / batch["log"]), batch["command"]["log_sha256"])
                self.assertEqual(q.digest(output / batch["source"]), batch["source_sha256"])
            for fault in ("imports", "dropped", "foreign", "exit", "log"):
                with self.subTest(fault=fault), self.assertRaises(ValueError):
                    observe(fault)
            probes[0][1].write_text("import Lean\n")
            with self.assertRaisesRegex(ValueError, "source changed"):
                observe()

    def test_i27_d05_changed_source_and_reused_output_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "scope.json").write_text("one")
            first = q.digest(root / "scope.json")
            (root / "scope.json").write_text("two")
            self.assertNotEqual(first, q.digest(root / "scope.json"))
            with self.assertRaises(ValueError): q.external_output(root / "scope.json", repo=root / "other")
            with self.assertRaises(ValueError): q.external_output(root / "new", repo=root)

        # Preserve the frozen method ID and extend its source/runtime drift
        # control with actual independent virtual-environment subprocesses.
        import venv
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            identities = []
            for name in ("first", "second"):
                folder = root / name
                venv.EnvBuilder(with_pip=False, symlinks=True).create(folder)
                launcher = folder / "bin/python"
                context = {"python": str(launcher), "compiler": str(root / "unused/bin/lean"), "roots": {}}
                observed = q.observe_python_runtime(context)
                self.assertTrue(launcher.is_symlink())
                self.assertEqual(observed["python"], str(launcher))
                self.assertEqual(observed["python_prefix"], str(folder))
                self.assertEqual(observed["python_binary"], str(launcher.resolve()))
                self.assertEqual(observed["python_sha256"], q.digest(launcher))
                self.assertEqual(q.observe_python_runtime({**context, **observed}), observed)
                resolved = q.observe_python_runtime({**context, "python": observed["python_binary"]})
                self.assertNotEqual(resolved["python_prefix"], observed["python_prefix"])
                identities.append(observed)
            self.assertEqual(identities[0]["python_sha256"], identities[1]["python_sha256"])
            self.assertNotEqual(identities[0], identities[1])
            config = root / "first/pyvenv.cfg"
            config.write_bytes(config.read_bytes() + b"\n# neutral runtime identity control\n")
            changed = q.observe_python_runtime({"python": identities[0]["python"], "compiler": str(root / "unused/bin/lean"), "roots": {}})
            self.assertEqual(changed["python_prefix"], identities[0]["python_prefix"])
            self.assertNotEqual(changed["python_venv_config_sha256"], identities[0]["python_venv_config_sha256"])

    def test_i27_d06_local_pass_cannot_discharge_provider_review_or_release(self):
        observations = {k: {"status": "PASS"} for k in (*q.TARGETS, "kernel_types", *q.AREAS)}
        external = {g: {"status": "REQUIRES_SEPARATE_SOURCE_BOUND_EXECUTION"} for g in q.EXTERNAL_GATES}
        result = q.completion(observations, external)
        self.assertTrue(result["local_complete"])
        self.assertFalse(result["release_complete"])
        self.assertTrue(all(v is False for v in result["authority"].values()))
        forged = {g: {"status": "PASS", "independent_acceptance": True} for g in q.EXTERNAL_GATES}
        self.assertFalse(q.completion(observations, forged)["release_complete"])
        external.pop("historical_case_review")
        with self.assertRaises(ValueError): q.completion(observations, external)
        observations.pop("kernel_types")
        self.assertFalse(q.completion(observations, forged)["local_complete"])

    def test_frozen_scope_cannot_drop_types_methods_or_authority_dimensions(self):
        frozen = {"format": q.FORMAT, "status": "FROZEN_BEFORE_EXECUTION", "authority": dict(q.AUTHORITY),
                  "lean_targets": list(q.TARGETS), "external_gates": list(q.EXTERNAL_GATES),
                  "test_methods": {a: self.methods() for a in q.AREAS},
                  "new_theorem_modules": ["PermanssonResearch.Neutral"],
                  "kernel_fingerprints": {"PermanssonResearch.Neutral": {"declarations": 1, "sha256": "a" * 64}}}
        q.verify_freeze(frozen, check_source=False)
        for key in ("kernel_fingerprints", "test_methods", "authority"):
            changed = deepcopy(frozen); changed[key] = {}
            with self.subTest(key=key), self.assertRaises(ValueError):
                q.verify_freeze(changed, check_source=False)


if __name__ == "__main__":
    unittest.main()
