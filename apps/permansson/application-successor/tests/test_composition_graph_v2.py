"""Fixed source closure, installed graph, child binding and cumulative work tests."""
from copy import deepcopy
from hashlib import sha256
from importlib.resources import files
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

APP = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(APP / "src"))
from permansson_app.composition_v2.receivers import source_boundary, verified_sources
from permansson_app.composition_v2.source_pins import PINNED
from permansson_app.identity import canonical_bytes
from permansson_app.successor_candidate_v2 import run

REQUEST = json.loads(files("permansson_app").joinpath("data/successor_candidate_examples.v2.json").read_bytes())["cases"]["native_r1_r5"]


class CompositionGraphV2Tests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.request = self.root / "request.json"
        self.request.write_bytes(canonical_bytes(REQUEST))
        self.output = self.root / "result.json"

    def test_complete_source_capsule_has_exact_bytes(self):
        result = verified_sources()
        self.assertEqual(set(result), set(PINNED))
        self.assertEqual(len(result), 24)
        for path, raw in result.items():
            self.assertEqual(sha256(raw).hexdigest(), PINNED[path])

    def test_preloaded_foreign_source_is_rejected(self):
        marker = object()
        with patch.dict(sys.modules, {"verification.injected": marker}):
            with self.assertRaises(ValueError):
                with source_boundary():
                    self.fail("foreign module accepted")
            # A poisoned caller is not permission to weaken the source guard.
            # A fresh public worker must succeed and leave the caller intact.
            report = run(self.request, self.output)
            replay = self.root / "isolated-replay.json"
            checked = run(self.request, replay, self.output)
            self.assertIs(checked["verified_prior"], True)
            self.assertEqual(report["receipt_sha256"], checked["receipt_sha256"])
            self.assertEqual(self.output.read_bytes(), replay.read_bytes())
            self.assertIs(sys.modules["verification.injected"], marker)

    def test_installed_graph_preserves_physical_law_and_parent_edges(self):
        run(self.request, self.output)
        receipt = json.loads(self.output.read_bytes())["result"]
        self.assertEqual(receipt["independent_check"]["upstream_checked_nodes"], 14)
        self.assertEqual(receipt["independent_check"]["checked_role"], "k0")
        self.assertEqual(receipt["result"]["residence"]["terminal_joint_law"], ["1", "0", "0"])
        self.assertEqual(receipt["result"]["belief"]["optimum"], "1")
        self.assertEqual(receipt["source_mode"], "PACKAGED_FIXED_SOURCE_CLOSURE")
        self.assertFalse(receipt["result"]["independent_acceptance"])

    def test_wrong_role_property_horizon_and_label_are_rejected(self):
        mutations = (("coarse_role", "a1"), ("residence", {"target_states": [["foreign", "x"]],
                                                            "deadline": 1, "duration": 1}))
        for i, (key, value) in enumerate(mutations):
            obj = deepcopy(REQUEST)
            obj["subject"][key] = value
            self.request.write_bytes(canonical_bytes(obj))
            with self.subTest(key=key), self.assertRaises(ValueError):
                run(self.request, self.root / str(i))
        obj = deepcopy(REQUEST)
        obj["subject"]["residence"]["duration"] = 2
        self.request.write_bytes(canonical_bytes(obj))
        with self.assertRaises(ValueError):
            run(self.request, self.output)

    def test_custom_rule_cycle_and_missing_start_are_rejected(self):
        for name, value in (("rules", ["R1", "R1"]), ("edges", [[0, 0]]), ("executable", "anything")):
            obj = deepcopy(REQUEST)
            obj["subject"][name] = value
            self.request.write_bytes(canonical_bytes(obj))
            with self.subTest(name=name), self.assertRaises(ValueError):
                run(self.request, self.root / name)
        obj = deepcopy(REQUEST)
        obj["subject"]["belief"]["prior"].pop()
        self.request.write_bytes(canonical_bytes(obj))
        with self.assertRaises(ValueError):
            run(self.request, self.output)

    def test_rehashed_parent_and_promoted_result_cannot_replay(self):
        run(self.request, self.output)
        good = json.loads(self.output.read_bytes())
        for i, key in enumerate(("parent", "law", "authority")):
            changed = deepcopy(good)
            graph = changed["result"]["result"]
            if key == "parent":
                graph["edges"]["belief_source"]["receipt_sha256"] = "0" * 64
                graph["quotient_receipt"]["nodes"][0]["receipt_sha256"] = "0" * 64
            elif key == "law":
                graph["belief"]["selected_terminal_law"].reverse()
            else:
                graph["independent_acceptance"] = True
            prior = self.root / f"prior-{i}"
            prior.write_bytes(canonical_bytes(changed))
            output = self.root / f"replayed-{i}"
            with self.subTest(key=key), self.assertRaises(ValueError):
                run(self.request, output, prior)
            self.assertFalse(output.exists())

    def test_two_arithmetic_passes_cannot_reset_the_allowance(self):
        run(self.request, self.output)
        report = json.loads(self.output.read_bytes())["result"]["independent_check"]
        used = report["shared_work_units"]
        package = str(Path(files("permansson_app")).parent)
        launcher = ("import sys; sys.path.insert(0,sys.argv[1]); "
                    "from permansson_app.composition_v2.graph import compute_installed; "
                    "from permansson_app.strict_json import strict_loads; "
                    "from permansson_app.identity import canonical_bytes; "
                    "r=strict_loads(open(sys.argv[2],'rb').read()); "
                    "compute_installed(canonical_bytes(r['subject']),work_limit=int(sys.argv[3]))")
        for limit, succeeds in ((used, True), (used - 1, False)):
            process = subprocess.run([sys.executable, "-I", "-S", "-B", "-c", launcher,
                                      package, str(self.request), str(limit)],
                                     cwd=self.root, capture_output=True, timeout=30)
            self.assertEqual(process.returncode == 0, succeeds, process.stderr.decode())


if __name__ == "__main__":
    unittest.main()
