"""Pipeline contract controls; synthetic stage doubles are never kernel evidence."""
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

APP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(APP / "src"))
from permansson_app.errors import AppError
from permansson_app.identity import canonical_bytes
from permansson_app.federation.aggregate_budget_v2 import AggregateLedger, AggregateLimits, KernelObservation
from permansson_app.federation import registered_pipeline_v2 as pipeline
from permansson_app.federation import provider_artifacts_v2 as artifacts
from permansson_app.federation.runtime_closure_v2 import RuntimeClosure, inspect_runtime, materialize_runtime, executable_elf
from permansson_app.federation.static_supervisor_candidate_v2 import seccomp_instructions
from permansson_app.federation.worker_supervisor_v2 import execute_registered_pipeline
from permansson_app.federation.whole_run_candidate_v2 import run_contained, _require_guard_live, _finish_receiver_result


def elf(interpreter=None):
    count = 1 if interpreter is None else 2
    size = 64 + count * 56
    suffix = b"" if interpreter is None else interpreter.encode() + b"\0"
    header = b"\x7fELF\x02\x01\x01" + b"\0" * 9
    header += struct.pack("<HHIQQQIHHHHHH", 2, 62, 1, 0x401000, 64, 0, 0, 64, 56, count, 0, 0, 0)
    header += struct.pack("<IIQQQQQQ", 1, 5, 0, 0x400000, 0, size + len(suffix), size + len(suffix), 4096)
    if interpreter is not None:
        header += struct.pack("<IIQQQQQQ", 3, 4, size, 0, 0, len(suffix), len(suffix), 1)
    return header + suffix


def write_runtime(root, assets, programs):
    root.mkdir()
    rows = {}
    for path, (data, executable) in assets.items():
        target = root / path; target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data); target.chmod(0o755 if executable else 0o644)
        rows[path] = {"sha256": sha256(data).hexdigest(), "bytes": len(data), "executable": executable}
    manifest = {"format": "Permansson.App.RuntimeClosure.v2", "toolchain": "unit-runtime-not-native-evidence",
                "files": rows, "programs": programs}
    raw = canonical_bytes(manifest); (root / "runtime_manifest.v2.json").write_bytes(raw)
    return RuntimeClosure(root, sha256(raw).hexdigest()), manifest


def provision_fixture(root):
    provider = root / "provider"; provider.mkdir()
    components, rows, assets, programs = {}, {}, {}, {}
    for role in sorted(artifacts.COMPONENTS):
        native = role in ("matrix_driver", "rust_verifier", "node", "python")
        relative = "bin/" + role if native else "runtime/" + role
        if role == "sdk": relative = "sdk/encabulator_proof/__init__.py"
        data = elf() if native else ("# synthetic " + role + "\n").encode()
        target = provider / relative; target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data); target.chmod(0o755 if native else 0o644)
        components[role] = relative
        rows[relative] = {"sha256": sha256(data).hexdigest(), "bytes": len(data), "kind": "elf" if native else "script"}
        assets["provider/" + relative] = (data, native)
        if native: programs[role] = "provider/" + relative
    manifest = {"format": artifacts.FORMAT, "sources": deepcopy(artifacts.SOURCES),
                "rule_registries": artifacts.REGISTRY, "locks": artifacts.LOCKS, "components": components, "files": rows}
    raw = canonical_bytes(manifest); (provider / artifacts.MANIFEST).write_bytes(raw)
    runtime, _ = write_runtime(root / "runtime", assets, programs)
    mapping = {name: "provider/" + components[name] for name in ("planner", "reference_closed", "reference_conditional")}
    return pipeline.PipelineProvision(root / "cgroup", root / "private", runtime, provider,
        artifacts.InstallationExpectation(sha256(raw).hexdigest()), 65536, 65536, mapping)


def matrix_request():
    return {"format": pipeline.arithmetic.REQUEST, "operation": "matrix_product", "profile": "i64",
            "left": [["2", "1/2"]], "right": [["3"], ["4"]]}


class RuntimeClosureTests(unittest.TestCase):
    def test_exact_snapshot_is_independent_of_later_provider_changes(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            closure, _ = write_runtime(root / "source", {"bin/probe": (elf(), True), "lib/data": (b"frozen", False)}, {"probe": "bin/probe"})
            dest = root / "private"; dest.mkdir()
            charges = []
            result = materialize_runtime(closure, dest, charges.append)
            (closure.root / "lib/data").write_bytes(b"changed")
            self.assertEqual((dest / "lib/data").read_bytes(), b"frozen")
            self.assertEqual((dest / "bin/probe").stat().st_mode & 0o777, 0o555)
            self.assertEqual(result["manifest_sha256"], closure.manifest_sha256)
            self.assertTrue(charges)

    def test_dynamic_interpreter_must_be_in_the_exact_inventory(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            closure, _ = write_runtime(root / "bad", {"bin/program": (elf("/lib/loader.so"), True)}, {"program": "bin/program"})
            with self.assertRaises(AppError): inspect_runtime(closure)
            closure, _ = write_runtime(root / "good", {"bin/program": (elf("/lib/loader.so"), True),
                "lib/loader.so": (elf(), True)}, {"program": "bin/program"})
            self.assertEqual(inspect_runtime(closure)["programs"], {"program": "bin/program"})

    def test_extra_file_symlink_and_changed_asset_reject_before_execution(self):
        with tempfile.TemporaryDirectory() as temp:
            closure, _ = write_runtime(Path(temp) / "runtime", {"bin/probe": (elf(), True)}, {"probe": "bin/probe"})
            extra = closure.root / "extra"; extra.write_bytes(b"extra")
            with self.assertRaises(AppError): inspect_runtime(closure)
            extra.unlink(); extra.symlink_to(closure.root / "bin/probe")
            with self.assertRaises(AppError): inspect_runtime(closure)
            extra.unlink(); (closure.root / "bin/probe").write_bytes(elf() + b"change")
            with self.assertRaises(AppError): inspect_runtime(closure)

    def test_reserved_host_paths_and_script_execution_rejected(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            closure, _ = write_runtime(root / "proc", {"proc/self": (b"fake", False), "bin/probe": (elf(), True)}, {"probe": "bin/probe"})
            with self.assertRaises(AppError): inspect_runtime(closure)
            closure, _ = write_runtime(root / "script", {"bin/probe": (b"#!/bin/sh\n", True)}, {"probe": "bin/probe"})
            with self.assertRaises(AppError): inspect_runtime(closure)

    def test_source_pins_and_runtime_binary_roles_cannot_be_substituted(self):
        with tempfile.TemporaryDirectory() as temp:
            provision = provision_fixture(Path(temp))
            installed, runtime, _ = pipeline.prepare_provision(provision)
            self.assertEqual(installed["status"], "INSTALLED_ASSET_BYTES_MATCHED_ONLY")
            self.assertFalse(installed["native_execution_observed"])
            bad = deepcopy(provision.assets); bad["planner"] = bad["reference_closed"]
            with self.assertRaises(AppError): pipeline.prepare_provision(pipeline.PipelineProvision(
                provision.delegation, provision.runtime_parent, provision.runtime, provision.installation_root,
                provision.installation_expectation, provision.worker_uid, provision.worker_gid, bad))

    def test_native_wire_preserves_encabulator_final_newline(self):
        raw = pipeline._native({"type": "test", "x": "1/2"})
        self.assertTrue(raw.endswith(b"\n"))
        self.assertNotEqual(raw, canonical_bytes({"type": "test", "x": "1/2"}))


class WholePipelineTests(unittest.TestCase):
    def test_final_receiver_decode_cpu_is_in_the_returned_accounting(self):
        # A real host-finalization control, not a kernel containment claim.
        ledger = AggregateLedger(AggregateLimits(), KernelObservation(
            "a" * 32, (1, 2), time.monotonic_ns(), 0, 0, 0, False))
        before = []
        def decode(raw, enclosing):
            before.append(enclosing["trusted_receiver_cpu_us"])
            end = time.process_time_ns() + 2_000_000
            while time.process_time_ns() < end:
                pass
            return {"decoded": json.loads(raw), "enclosing": enclosing}
        decoded, accounting = _finish_receiver_result(b'{"value":7}', ledger,
            time.process_time_ns(), decode)
        self.assertEqual(decoded["decoded"], {"value": 7})
        self.assertIs(decoded["enclosing"], accounting)
        self.assertGreaterEqual(accounting["trusted_receiver_cpu_us"] - before[0], 2000)
        self.assertFalse(accounting["kernel_enforcement_verified"])

    def test_final_receiver_decode_failure_or_exhaustion_cannot_publish(self):
        for failure in ("invalid_decode", "cpu_exhaustion"):
            with self.subTest(failure=failure), tempfile.TemporaryDirectory() as temp:
                target = Path(temp) / "result"
                ledger = AggregateLedger(AggregateLimits(cpu_us=20_000), KernelObservation(
                    "a" * 32, (1, 2), time.monotonic_ns(), 0, 0, 0, False))
                entered = []
                def decode(raw, enclosing):
                    entered.append(True)
                    if failure == "invalid_decode":
                        end = time.process_time_ns() + 2_000_000
                        while time.process_time_ns() < end:
                            pass
                        raise ValueError("receiver envelope cannot be decoded")
                    end = time.process_time_ns() + 30_000_000
                    while time.process_time_ns() < end:
                        pass
                    return {"retained": raw}
                with self.assertRaises((ValueError, AppError)):
                    _finish_receiver_result(b"retained wire bytes", ledger,
                        time.process_time_ns(), decode, target)
                self.assertEqual(entered, [True])
                self.assertFalse(target.exists())
                if failure == "cpu_exhaustion":
                    self.assertEqual(ledger.snapshot()["status"], "BUDGET_EXHAUSTED")
                else:
                    self.assertGreaterEqual(ledger.snapshot()["trusted_receiver_cpu_us"], 2000)

    def test_cancellation_during_final_receiver_work_prevents_result(self):
        for when in ("decode_before_publication", "last_accounting_without_publication"):
            read_fd, write_fd = os.pipe()
            try:
                with self.subTest(when=when), tempfile.TemporaryDirectory() as temp:
                    target = Path(temp) / "result"
                    ledger = AggregateLedger(AggregateLimits(), KernelObservation(
                        "a" * 32, (1, 2), time.monotonic_ns(), 0, 0, 0, False))
                    observe = ledger.observe_trusted_overhead
                    calls = []
                    def observe_and_cancel(**kwargs):
                        observe(**kwargs)
                        calls.append(True)
                        if when == "last_accounting_without_publication" and len(calls) == 3:
                            os.write(write_fd, b"cancel")
                    def decode(raw, enclosing):
                        if when == "decode_before_publication":
                            os.write(write_fd, b"cancel")
                        return {"decoded": raw}
                    with patch.object(ledger, "observe_trusted_overhead", side_effect=observe_and_cancel):
                        with self.assertRaises(AppError) as failure:
                            _finish_receiver_result(b"retained wire bytes", ledger,
                                time.process_time_ns(), decode,
                                target if when == "decode_before_publication" else None, read_fd)
                    self.assertEqual(failure.exception.code, "WHOLE_RUN_CANCELLED")
                    self.assertFalse(target.exists())
            finally:
                os.close(read_fd); os.close(write_fd)

    def test_pipeline_materializes_result_only_in_the_charged_decoder(self):
        import base64
        fields = ("request", "candidate", "goal", "subject", "result", "evidence", "log", "reference", "native_policy")
        envelope = {"profile_id": "encabulator-v2-i64", "mode": "native_numeric",
            "environment": {}, "accounting": {"output_bytes": 1}, "reference_execution": {},
            "used": {"premise": base64.b64encode(b"premise").decode()},
            **{name: base64.b64encode(name.encode()).decode() for name in fields}}
        wire = canonical_bytes(envelope)
        active = False
        literal_decoder = pipeline.strict_loads
        def guarded_decode(*args, **kwargs):
            self.assertTrue(active, "large materialization escaped whole-run accounting")
            return literal_decoder(*args, **kwargs)
        def contained(operation, *, receiver_decode, **kwargs):
            nonlocal active
            enclosing = {"output_bytes": len(wire)}
            active = True
            try:
                decoded = receiver_decode(wire, enclosing)
            finally:
                active = False
            enclosing["final_host_accounting"] = "observed after decode"
            return decoded, enclosing
        with tempfile.TemporaryDirectory() as temp:
            provision = provision_fixture(Path(temp))
            with patch.object(pipeline, "strict_loads", side_effect=guarded_decode), patch(
                    "permansson_app.federation.whole_run_candidate_v2.run_contained", side_effect=contained):
                result = pipeline.observe_registered_pipeline("encabulator-v2-i64", b"request", provision)
        self.assertEqual(result.reference, b"reference")
        self.assertEqual(result.used, {"premise": b"premise"})
        self.assertEqual(result.accounting["enclosing"]["final_host_accounting"], "observed after decode")
        self.assertFalse(result.accounting["aggregate_enforcement_qualified"])

    def test_guard_eof_at_final_receiver_iteration_is_never_success(self):
        for marker in (None, b"X", b"F"):
            read_fd, write_fd = os.pipe()
            try:
                # Receiver completion is already held in the local statuses;
                # the guard's reap may race the final output EOF observation.
                _require_guard_live(read_fd, 123, {456: 0})
                if marker is not None: os.write(write_fd, marker)
                os.close(write_fd); write_fd = None
                with self.subTest(marker=marker), self.assertRaises(AppError):
                    _require_guard_live(read_fd, 123, {456: 0})
            finally:
                os.close(read_fd)
                if write_fd is not None: os.close(write_fd)

    def test_native_receipt_binds_all_three_inputs_source_registry_and_used_premises(self):
        antecedent = {"type": "matrixLowerBound", "matrix": [["1"]], "lowerBound": "1"}
        goal = pipeline._native({"format": "riemann-encabulator/conditional-goal-v1", "antecedents": [antecedent], "consequent": antecedent})
        proof = pipeline._native({"format": "riemann-encabulator/conditional-proof-v1", "steps": [{"rule": "assume", "hypothesis": 0}]})
        policy = pipeline._native({"allowedAssumptions": [antecedent]})
        receipt = {"format": "riemann-encabulator/conditional-receipt-v1", "status": "conditional", "statement": antecedent,
                   "usedAssumptions": [antecedent], "usedAntecedentIndices": [0], "work": 1,
                   "proofSha256": sha256(proof).hexdigest(), "goalSha256": sha256(goal).hexdigest(),
                   "policySha256": sha256(policy).hexdigest(), "registrySha256": pipeline.REGISTRY["conditional"],
                   "verifierSourceSha256": pipeline.VERIFIER_SOURCE}
        self.assertTrue(pipeline.check_native_receipt("conditional", proof, goal, policy, pipeline._native(receipt)))
        reference = {key: value for key, value in receipt.items() if key not in ("registrySha256", "verifierSourceSha256", "work")}
        reference["format"] = "riemann-encabulator/conditional-python-replay-v1"
        self.assertEqual(pipeline.check_conditional_reference(proof, goal, policy, pipeline._native(receipt), pipeline._native(reference)), pipeline._native(reference))
        for key, value in (("proofSha256", "0" * 64), ("goalSha256", "0" * 64), ("policySha256", "0" * 64),
                           ("registrySha256", "0" * 64), ("verifierSourceSha256", "0" * 64),
                           ("usedAssumptions", []), ("usedAntecedentIndices", []), ("status", "established")):
            altered = {**receipt, key: value}
            with self.subTest(field=key), self.assertRaises(AppError):
                pipeline.check_native_receipt("conditional", proof, goal, policy, pipeline._native(altered))
        altered = {**reference, "usedAntecedentIndices": [], "usedAssumptions": []}
        with self.assertRaises(AppError):
            pipeline.check_conditional_reference(proof, goal, policy, pipeline._native(receipt), pipeline._native(altered))

    def test_scalar_exp_has_independent_numeric_check_and_requires_a_real_driver(self):
        request = {"format": pipeline.exponential.REQUEST, "interval": ["1", "1"], "terms": 2, "threshold": None}
        result = json.loads(pipeline.check_pipeline_candidate("encabulator-v2-exp", canonical_bytes(request), b'["5/2","49/18"]'))
        self.assertEqual(result["interval"], ["5/2", "49/18"])
        self.assertEqual(result["authority"]["native_execution"], "NOT_OBSERVED")
        with self.assertRaises(ValueError):
            pipeline.check_pipeline_candidate("encabulator-v2-exp", canonical_bytes(request), b'["5/2","3"]')
        with tempfile.TemporaryDirectory() as temp:
            provision = provision_fixture(Path(temp))
            _, runtime, manifest = pipeline.prepare_provision(provision)
            with self.assertRaises(AppError): pipeline._validate_exp_driver(provision, runtime, manifest)

    def test_real_dynamic_filter_allows_pipes_and_denies_network_and_new_images(self):
        # A real seccomp syscall control only; no cgroup or provider qualification.
        source = str(APP / "src")
        code = """import os,socket,errno
from permansson_app.federation.static_supervisor_candidate_v2 import _prctl,_install_seccomp
_prctl(38,1);_install_seccomp(dynamic_runtime=True)
left,right=os.pipe();os.write(right,b'x');assert os.read(left,1)==b'x';os.close(left);os.close(right)
try:socket.socket(socket.AF_INET,socket.SOCK_STREAM)
except OSError as error:assert error.errno==errno.EPERM
else:os._exit(10)
try:os.memfd_create('forbidden')
except OSError as error:assert error.errno==errno.EPERM
else:os._exit(11)
os.write(1,b'DYNAMIC_FILTER_CONTROL_ONLY\\n')
"""
        result = subprocess.run([sys.executable, "-I", "-B", "-c", "import sys;sys.path.insert(0," + repr(source) + ");" + code], capture_output=True, timeout=10)
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stdout, b"DYNAMIC_FILTER_CONTROL_ONLY\n")

    def test_trusted_receiver_overhead_shares_cpu_and_memory_budget(self):
        for field in ("cpu", "memory"):
            ledger = AggregateLedger(AggregateLimits(cpu_us=10, memory_bytes=100), KernelObservation("a" * 32, (1, 2), 1, 0, 0, 0, False))
            ledger.observe(KernelObservation("a" * 32, (1, 2), 2, 6, 60, 0, False))
            with self.assertRaises(AppError):
                ledger.observe_trusted_overhead(cpu_us=5 if field == "cpu" else 0, memory_peak_bytes=41 if field == "memory" else 0)
            self.assertEqual(ledger.snapshot()["status"], "BUDGET_EXHAUSTED")
            self.assertFalse(ledger.snapshot()["kernel_enforcement_verified"])

    def test_trusted_overhead_cannot_reset_between_stages(self):
        ledger = AggregateLedger(AggregateLimits(), KernelObservation("a" * 32, (1, 2), 1, 0, 0, 0, False))
        ledger.observe_trusted_overhead(cpu_us=10, memory_peak_bytes=100)
        with self.assertRaises(AppError): ledger.observe_trusted_overhead(cpu_us=9, memory_peak_bytes=100)

    def test_post_quiescence_finalization_still_consumes_wall_budget(self):
        ledger = AggregateLedger(AggregateLimits(wall_ns=100), KernelObservation("a" * 32, (1, 2), 1, 0, 0, 0, False))
        ledger.observe(KernelObservation("a" * 32, (1, 2), 2, 1, 1, 0, False))
        ledger.observe_trusted_overhead(cpu_us=1, memory_peak_bytes=1, monotonic_ns=50)
        self.assertEqual(ledger.snapshot()["wall_ns"], 49)
        with self.assertRaises(AppError):
            ledger.observe_trusted_overhead(cpu_us=2, memory_peak_bytes=1, monotonic_ns=102)
        self.assertEqual(ledger.snapshot()["status"], "BUDGET_EXHAUSTED")

    def test_actual_unqualified_host_refuses_before_operation_or_fork(self):
        with patch("os.fork", side_effect=AssertionError("no fork on this unqualified host")):
            with self.assertRaises(AppError): run_contained(lambda _: b"must not execute", delegation=Path("/tmp"), limits=AggregateLimits())
            with self.assertRaises(AppError): execute_registered_pipeline("encabulator-v2-i64", canonical_bytes(matrix_request()))

    def test_profile_or_original_request_substitution_rejected(self):
        request = canonical_bytes(matrix_request())
        with self.assertRaises(AppError): pipeline.parse_request("encabulator-v2-i128", request)
        bad = {"request": matrix_request(), "prepared": {}, "installation_sha256": "0" * 64}
        with self.assertRaises(AppError): pipeline.parse_request("encabulator-v2-i64", canonical_bytes(bad))
        with self.assertRaises(AppError): pipeline.check_pipeline_candidate("encabulator-v2-i64", request, b'{"matrix":[["7"]]}')
        checked = json.loads(pipeline.check_pipeline_candidate("encabulator-v2-i64", request, b'{"matrix":[["8"]]}'))
        self.assertEqual(checked["result"]["matrix"], [["8"]])
        self.assertTrue(all(value is False for value in checked["authority"].values()))

    def test_complete_stage_order_requires_actual_provider_bytes(self):
        class FakeSupervisor:
            # A deterministic process double, deliberately no kernel claim.
            instances = []
            output = b"8\n"
            def __init__(self, *args, **kwargs):
                self.ledger = AggregateLedger(kwargs["limits"], KernelObservation("b" * 32, (2, 3), 1, 0, 0, 0, False))
                self.domain = SimpleNamespace(ledger=self.ledger)
                self.results = []; self.last_outputs = {}; self.closed = False
                self.instances.append(self)
            def __enter__(self): return self
            def __exit__(self, *_): self.closed = True
            def program(self, name): return name
            def receiver_step(self, role, operation):
                self.ledger.begin_attempt(role); result = operation(); self.ledger.charge_output(len(result))
                self.ledger.finish_attempt(exit_code=0, independent_check_passed=True)
                self.results.append({"role": role}); return result
            def attempt(self, role, program, arguments=(), **kwargs):
                self.ledger.begin_attempt(role); self.ledger.charge_output(len(self.output))
                passed = kwargs["output_checker"](self.output)
                self.ledger.finish_attempt(exit_code=0, independent_check_passed=passed)
                self.results.append({"role": role, "program": program})
                self.last_outputs = {"stdout": self.output}
                return {"status": "LITERAL_OBSERVED_PASS" if passed else "EXECUTION_FAILURE"}
        with tempfile.TemporaryDirectory() as temp:
            provision = provision_fixture(Path(temp))
            with patch.object(pipeline, "RuntimeSupervisorCandidate", FakeSupervisor):
                run = pipeline._run_stages("encabulator-v2-i64", canonical_bytes(matrix_request()), provision, AggregateLimits(), None)
                self.assertEqual(run.result, b'{"matrix":[["8"]]}')
                self.assertEqual(run.mode, "native_numeric")
                self.assertEqual([x["role"] for x in FakeSupervisor.instances[-1].results],
                    ["producer", "provider", "native_verifier", "independent_checker", "finalize"])
                self.assertFalse(run.accounting["kernel_enforcement_verified"])
                self.assertTrue(FakeSupervisor.instances[-1].closed)
                FakeSupervisor.output = b"7\n"
                with self.assertRaises(AppError):
                    pipeline._run_stages("encabulator-v2-i64", canonical_bytes(matrix_request()), provision, AggregateLimits(), None)
                self.assertTrue(FakeSupervisor.instances[-1].closed)


if __name__ == "__main__": unittest.main()
