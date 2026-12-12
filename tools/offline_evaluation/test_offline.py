"""Integration and rejection checks for the retained reference delivery."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import build
from evaluate import digest, read, save


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--delivery", type=Path, required=True)
    parser.add_argument("--wheelhouse", type=Path, required=True)
    parser.add_argument("--execute", action="store_true", help="Also run the trusted reference wheel")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        kit = base / "kit"
        build.build(args.delivery, args.wheelhouse, kit, build.REFERENCE)

        class OfflineTests(unittest.TestCase):
            def launch(self, *arguments, ok=True):
                result = subprocess.run([sys.executable, "-I", "-B", kit / "evaluate.py", *arguments],
                                        capture_output=True, text=True, timeout=600)
                self.assertEqual(result.returncode == 0, ok, result.stderr)
                return result.stdout

            def test_reproducible(self):
                self.assertEqual(digest(kit / "input-digests.json"),
                                 "e8ac8ad54f113b00d547bcb393b1f7bda55d28edd405e7de6a272e4c387ea030")
                self.assertEqual(digest(kit / "Permansson-47-Examples.html"),
                                 "ef5e15a0da88d7b84fce4da66b63e1018fff997377b0f73a6fc4bdba1c489b3e")
                self.assertEqual(len(self.launch("--list").splitlines()), 47)
                # Exercise the explicit four-pin CLI independently of the shorthand.
                pins = [v for k, value in build.REFERENCE.items() for v in ("--" + k.replace("_", "-"), value)]
                other = base / "second"
                subprocess.run([sys.executable, "-I", "-B", HERE / "build.py", *pins,
                                "--delivery", args.delivery, "--wheelhouse", args.wheelhouse,
                                "--output", other], check=True)
                self.assertEqual(digest(kit / "SHA256SUMS"), digest(other / "SHA256SUMS"))
                subprocess.run(["sha256sum", "--quiet", "-c", "SHA256SUMS"], cwd=kit, check=True)

            def test_incorrect_pins(self):
                for key, value in build.REFERENCE.items():
                    with self.subTest(key=key), self.assertRaises(ValueError):
                        build.build(args.delivery, args.wheelhouse, base / "reject",
                                    {**build.REFERENCE, key: "0" * len(value)})
                    self.assertFalse((base / "reject").exists())

            def test_changed_authority_and_lane(self):
                report = build.verify_delivery(args.delivery, build.REFERENCE)
                matrix = report["installed"]
                row = matrix["builder_wheel"]["linux-x86_64-cpython-3.13"]
                row["cases"].pop("history_exact_numeric")
                folder = base / "broken"
                for child in ("app", "cases"):
                    (folder / child).mkdir(parents=True)
                with self.assertRaisesRegex(ValueError, "case hashes"):
                    build.copy_inputs(args.delivery, folder, build.REFERENCE, report)
                receipt = read(kit / "cases/history_exact_numeric.receipt")
                receipt["authority"]["release_authorized"] = True
                save(folder / "bad.receipt", receipt)
                with self.assertRaisesRegex(ValueError, "authority"):
                    build.evaluate.validate_receipt(folder / "bad.receipt", receipt["request_bytes_sha256"],
                                                    {(receipt["profile"], receipt["mode"])})

            def test_swapped_runtime(self):
                folder = base / "swapped"
                (folder / "runtime").mkdir(parents=True)
                first, second = list(build.RUNTIME)[:2]
                (folder / first).write_bytes((args.wheelhouse / second).read_bytes())
                with self.assertRaisesRegex(ValueError, "runtime"):
                    build.copy_runtime(folder, folder)

            def test_modified_inputs(self):
                for path in (kit / "input-digests.json", kit / "cases/history_exact_numeric.request",
                             kit / "cases/history_exact_numeric.receipt", kit / "requirements-runtime.lock",
                             next((kit / "app").glob("*.whl")), next((kit / "runtime").glob("*.whl"))):
                    with self.subTest(path=path):
                        original = path.read_bytes()
                        try:
                            path.write_bytes(original + b"\n")
                            self.launch("--list", ok=False)
                        finally:
                            path.write_bytes(original)
                extra = kit / "runtime/unexpected.whl"
                try:
                    extra.symlink_to(kit / "requirements-runtime.lock")
                    self.launch("--list", ok=False)
                finally:
                    extra.unlink()

            def test_selection_and_output(self):
                self.launch("--case", "unknown", "--output", base / "unknown", ok=False)
                self.launch("--case", "history_exact_numeric", "--output", base, ok=False)
                self.launch("--output", kit / "inside", ok=False)
                self.launch("--model", base, "--output", base / "bad", ok=False)
                self.assertFalse(any(p.exists() for p in (base / "unknown", kit / "inside", base / "bad")))

            @unittest.skipUnless(args.execute, "use --execute to run the bounded native worker")
            def test_worker(self):
                self.launch("--output", base / "all")
                summary = read(base / "all/summary.json")
                self.assertIs(summary["all_47_matched"], True)
                self.assertEqual(summary["matched"], 47)
                self.assertIs(summary["release_authorized"], False)
                self.launch("--model", kit / "history-half.json", "--output", base / "model")
                self.assertIs(read(base / "model/summary.json")["all_47_matched"], False)
                result = base / "model/result.json"
                self.assertEqual(digest(result),
                                 "718709f4257aa86a9125b30ecc7506cc6411899790c57e8fda4b02a8463392b9")
                self.assertEqual(read(result)["result"]["max_tv"], "1/2")
                bad = read(kit / "history-half.json")
                bad["profile"] = "unknown"
                save(base / "unknown.json", bad)
                self.launch("--model", base / "unknown.json", "--output", base / "rejected", ok=False)
                self.assertFalse((base / "rejected/summary.json").exists())
                self.assertFalse((base / "rejected/result.json").exists())

        suite = unittest.defaultTestLoader.loadTestsFromTestCase(OfflineTests)
        return 0 if unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(main())
