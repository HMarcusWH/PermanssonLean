"""These tests run against the source tree and the installed source-free mirror."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from permansson_app import successor_examples_v2 as examples
from permansson_app.successor_candidate_v2 import compute
from permansson_app.strict_json import strict_loads


def fixture_worker(request, output, prior=None):
    # The installed qualification independently exercises run() for every case.
    actual = compute(request.read_bytes(), strict_loads(prior.read_bytes()) if prior else None)
    raw = examples.literal(actual)
    output.write_bytes(raw)
    return {"receipt_sha256": sha256(raw).hexdigest(), "verified_prior": prior is not None}


class PackagedExamples(unittest.TestCase):
    def test_all_pairs_have_a_packaged_request(self):
        cases = examples.catalog()
        self.assertEqual(len(cases), 47)
        observed = {(r["profile"], r["mode"]) for r in cases.values()}
        expected = {(p, m) for p, row in examples.registry()["profiles"].items() for m in row["modes"]}
        self.assertEqual(observed, expected)
        self.assertEqual(len({p for p, m in observed}), 20)

    def test_different_registry_or_missing_tuple_is_rejected(self):
        other = deepcopy(examples.registry())
        other["profiles"]["scalar_exp"]["modes"] = []
        with patch.object(examples, "registry", return_value=other), self.assertRaises(ValueError):
            examples.catalog()

    def test_unknown_or_path_shaped_case_creates_nothing(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d) / "new"
            for bad in ("../scalar_exp", "scalar_exp.receipt", "", "unknown", "*"):
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    examples.replay(out, bad)
                self.assertFalse(out.exists())

    def test_single_case_has_bound_source_without_compilation_or_release(self):
        with tempfile.TemporaryDirectory() as d, patch.object(examples, "run", fixture_worker):
            out = Path(d) / "new"
            name = "ct_endpoint_receiving_source"
            result = examples.replay(out, name)
            self.assertFalse(result["complete_catalogue"])
            self.assertFalse(result["release_authorized"])
            self.assertFalse(result["installed_qualification"])
            self.assertEqual(result["lean_execution"], "NOT_EXECUTED")
            self.assertEqual((out / "summary.json").read_bytes(), examples.literal(result))
            record = result["cases"][name]
            for suffix, key in ((".request", "request_bytes_sha256"), (".receipt", "receipt_bytes_sha256"),
                                (".checked", "receipt_bytes_sha256"), (".lean", "generated_source_sha256")):
                self.assertEqual(sha256((out / (name + suffix)).read_bytes()).hexdigest(), record[key])
            with self.assertRaises(FileExistsError):
                examples.replay(out, name)

    def test_changed_replay_never_publishes_summary(self):
        def changed(request, output, prior=None):
            report = fixture_worker(request, output, prior)
            if prior:
                output.write_bytes(output.read_bytes() + b" ")
            return report
        with tempfile.TemporaryDirectory() as d, patch.object(examples, "run", changed):
            folder = Path(d) / "output"
            with self.assertRaisesRegex(ValueError, "inconsistent"):
                examples.replay(folder, "scalar_exp")
            self.assertFalse((folder / "summary.json").exists())


if __name__ == "__main__":
    unittest.main()
