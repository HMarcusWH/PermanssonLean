"""The historical provider observation must agree across all recorded identities."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verification.research import unified_provider_census as census


class ProviderCensusBindingTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.history = (census.DIRECTORY / "source_inventory.v1.json").read_bytes()
        cls.observed = census.read("source_inventory.v2.json")

    def setUp(self):
        self.ownership = census.read("provider_ownership.v2.json")
        self.releases = census.read("release_sources.v2.json")
        self.report = census.read("historical_pointer_verification.v2.json")

    def validate(self):
        return census.validate(self.history, self.observed, self.ownership, self.releases, self.report)

    def test_owner_role_and_repository_must_both_match(self):
        owner = next(row for row in self.ownership["owners"] if row["id"] == "exact-arithmetic")
        for field, value in (("source_role", "E1"), ("repository", "HMarcusWH/Riemann-Encabulator")):
            with self.subTest(field=field), patch.dict(owner, {field: value}), self.assertRaises(ValueError):
                self.validate()

    def test_native_release_requires_repository_even_with_correct_commit(self):
        release = next(row for row in self.releases["releases"] if row["role"] == "E2")
        release["repository"] = "HMarcusWH/Riemann-Encabulator"
        with self.assertRaises(ValueError):
            self.validate()

    def test_observed_package_version_and_report_are_pinned(self):
        release = next(row for row in self.releases["releases"] if row["role"] == "E2")
        with patch.dict(release, package_version_observed="latest"), self.assertRaises(ValueError):
            self.validate()
        self.releases["source_observation_report"] = "different.json"
        with self.assertRaises(ValueError):
            self.validate()

    def test_missing_authority_flags_cannot_pass_vacuously(self):
        for record in (self.observed, self.report):
            with self.subTest(format=record["format"]), patch.dict(record, authority={}), self.assertRaises(ValueError):
                self.validate()

    def test_duplicate_json_fields_rejected_at_load(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "report.json").write_text('{"row": {"role":"E1","role":"E2"}}', encoding="utf-8")
            with patch.object(census, "DIRECTORY", root), self.assertRaisesRegex(ValueError, "duplicate JSON key"):
                census.read("report.json")

    def test_selected_finite_law_source_cannot_replace_the_later_observation(self):
        owner = next(row for row in self.ownership["owners"] if row["id"] == "finite-law")
        owner["new_current_observation"] = census.read("source_inventory.v1.json")["snapshots"]["F"]["commit"]
        with self.assertRaises(ValueError):
            self.validate()

    def test_duplicate_identities_cannot_collapse_to_the_expected_set(self):
        for key, rows in (("owners", self.ownership["owners"]), ("releases", self.releases["releases"]),
                          ("trees", self.report["current_tree_checks"])):
            with self.subTest(key=key):
                rows.append(deepcopy(rows[0]))
                try:
                    with self.assertRaises(ValueError):
                        self.validate()
                finally:
                    rows.pop()

    def test_all_observed_trees_required_independently_of_order(self):
        checks = self.report["current_tree_checks"]
        checks.reverse()
        self.assertEqual(self.validate()["current_repositories"], 5)
        checks.pop()
        with self.assertRaises(ValueError):
            self.validate()

    def test_tree_report_is_bound_to_pinned_observation(self):
        checks = self.report["current_tree_checks"]
        for field, value in (("commit", "main"), ("tree", "0" * 40), ("entries", 1),
                             ("blobs", 1), ("nontruncated", False), ("entries", float(checks[0]["entries"]))):
            with self.subTest(field=field), patch.dict(checks[0], {field: value}), self.assertRaises(ValueError):
                self.validate()

    def test_wrong_observed_digest_rejected(self):
        self.report["observed_inventory_sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            self.validate()

    def test_digest_binds_recorded_bytes_even_when_json_is_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("source_inventory.v1.json", "source_inventory.v2.json", "provider_ownership.v2.json",
                         "release_sources.v2.json", "historical_pointer_verification.v2.json"):
                (root / name).write_bytes((census.DIRECTORY / name).read_bytes())
            with (root / "source_inventory.v2.json").open("ab") as stream:
                stream.write(b"\n")
            with patch.object(census, "DIRECTORY", root), self.assertRaises(ValueError):
                census.validate_recorded()


class ReceiptTransitionTests(unittest.TestCase):
    """The stricter receipt checks must preserve the original A01 observations."""

    def test_exact_checker_transition_and_negative_controls(self):
        import subprocess
        from verification.research import native_a01_provenance_v3 as pins

        def git(*args):
            return subprocess.check_output(["git", "--no-replace-objects", "-C", str(census.ROOT), *args])

        head = git("rev-parse", "HEAD").decode().strip()
        manifest = "research/post_v201/composition/a01b_evidence_manifest.json"
        historical = {path: old for path, (old, _) in pins.CHECKER_CHANGES.items()
                      if not path.endswith("/__init__.py")}
        report = {"head": head}
        selected = pins.current_source_pins(git, manifest, historical, report)
        self.assertEqual(selected, {p: pins.CHECKER_CHANGES[p][1] for p in historical})
        self.assertEqual(set(report["native_release_transition"]["receipt_checkers"]), set(pins.CHECKER_CHANGES))
        binding = report["native_release_transition"]
        self.assertEqual(binding["native_040_package_blob"], pins.PACKAGE_040)
        self.assertEqual(binding["native_041"], {"package_blob": pins.PACKAGE_041,
                                                 "version_blob": pins.VERSION_041})
        changes = {**pins.CHECKER_CHANGES,
                   pins.PACKAGE: (pins.PACKAGE_040, pins.PACKAGE_041),
                   pins.VERSION_FILE: (pins.VERSION_040, pins.VERSION_041)}
        for revision, position in ((pins.BASE_040, 0), (head, 1)):
            for path, blobs in changes.items():
                def changed_git(*args):
                    result = git(*args)
                    if args[0] == "ls-tree" and args[3] == revision:
                        return result.replace(blobs[position].encode() + b"\t" + path.encode(),
                                              b"0" * 40 + b"\t" + path.encode())
                    return result

                with self.subTest(path=path, revision=revision), self.assertRaisesRegex(ValueError, "A01 source"):
                    pins.current_source_pins(changed_git, manifest, historical, {"head": head})
