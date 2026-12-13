"""Offline checks for the scoped editorial supplement. No semantic verdict."""
import hashlib
import json
from pathlib import Path
import re
import unittest

ROOT = Path(__file__).resolve().parents[2]
PAPER = ROOT / "paper2/next-edition-candidate"
NOVELTY = ROOT / "research/novelty"
REVIEW = ROOT / "docs/operations/PUBLICATION_SEMANTIC_REVIEW_V2.md"


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def snapshot(markdown):
    """Cover surrounding assumptions and all Lean sources linked in the review."""
    paths = {PAPER / f"sections/C{n}.tex" for n in (27, 32, 33, 34, 35, 36, 37)}
    paths.update(ROOT / path for path in re.findall(
        r"\]\(\.\./\.\./(PermanssonResearch/[\w/]+\.lean)\)", markdown
    ))
    paths.update([NOVELTY / "literature_register.v2.json", PAPER / "indices/statement_index.json"])
    hashes = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in sorted(paths)}
    return hashlib.sha256(json.dumps(hashes, sort_keys=True).encode()).hexdigest()


class PublicationSemanticReview(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.review = REVIEW.read_text(encoding="utf-8")
        cls.catalog = read_json(NOVELTY / "statement_catalog.v2.json")
        cls.index = read_json(PAPER / "indices/statement_index.json")
        cls.crosswalk = read_json(PAPER / "indices/source_crosswalk.json")

    def test_all_literals_match_and_new_rows_have_unique_notes(self):
        rows = [r for r in self.catalog["rows"]
                if r["namespace"] in ("paper_candidate", "paper_v2_0_1")]
        self.assertEqual((len(rows), len(self.index)), (165, 165))
        by_label = {r["literal_label"]: r for r in rows}
        self.assertEqual(len(by_label), 165)
        expected = []
        for item in self.index:
            label = item["label"]
            row = by_label.pop(label)
            literal = item["literal_statement_tex"]
            self.assertEqual(literal, row["literal_statement_tex"])
            self.assertIn(literal, (PAPER / item["file"]).read_text(encoding="utf-8"))
            digest = hashlib.sha256(literal.encode()).hexdigest()
            self.assertEqual(digest, item["statement_sha256"])
            if row["namespace"] == "paper_candidate":
                expected.append((label, digest[:16]))
                self.assertFalse(row["source_route_semantic_equivalence_certified"])
                self.assertFalse(row["novelty_accepted"])
                self.assertIsNone(row["independent_scholarly_review"])
        self.assertEqual(len(expected), 18)
        notes = re.findall(r"^- `([^`]+)` `([a-f0-9]{16})` — ", self.review, re.M)
        self.assertEqual(notes, expected)

    def test_route_counts_measure_proximity_only(self):
        labels = {r["label"] for r in self.index}
        routes = self.crosswalk["source_routes"]
        self.assertEqual(len(routes), 550)
        self.assertFalse(self.crosswalk["publication_approved"])
        self.assertIsNone(self.crosswalk["independent_review"])
        for role, expected in [("RETAINED_HISTORICAL_ROUTE", (538, 199, 69)),
                               ("CANDIDATE_SOURCE", (12, 12, 10))]:
            selected = [r for r in routes if r["source_role"] == role]
            attached = [r["nearest_preceding_label"] for r in selected
                        if r["nearest_preceding_label"] in labels]
            self.assertEqual((len(selected), len(attached), len(set(attached))), expected)
            for r in selected:
                self.assertFalse(r["semantic_equivalence_certified"])
                if role == "CANDIDATE_SOURCE":
                    self.assertIn(r["source_name"], self.review)
                    self.assertIn(r["source_path"], self.review)
                    self.assertEqual(hashlib.sha256((ROOT / r["source_path"]).read_bytes()).hexdigest(),
                                     r["source_sha256"])

    def test_open_obligations_and_separate_clarification(self):
        historical = self.catalog["historical_reconciliations"]
        notes = re.findall(r"^\| `(PRIOR-\d+/requirement_\d+)` \| (.+)$", self.review, re.M)
        self.assertEqual((len(historical), len(notes)), (9, 8))
        pending = [r for r in historical if r["status"] == "OPEN_SPECIFIC_HISTORICAL_RECONCILIATION"]
        self.assertCountEqual([r["id"] for r in pending], [key for key, _ in notes])
        for r in pending:
            self.assertFalse(r["independent_reconciliation_complete"])
            destinations = r["literal_historical_requirement"]["manuscript_destinations"]
            self.assertTrue(any(d["label"] in dict(notes)[r["id"]] for d in destinations))
        self.assertEqual([r["id"] for r in historical if r["status"] == "PRESERVED_WORDING_CLARIFICATION"],
                         ["PRIOR-040/requirement_4"])

    def test_reviewed_context_unchanged(self):
        self.assertIn("Reviewed inputs SHA-256 `" + snapshot(self.review) + "`", self.review)
        for source in read_json(NOVELTY / "literature_register.v2.json")["sources"]:
            if source["id"] in {"L05", "L08", "L11", "L12", "L13", "L17"}:
                self.assertIn(source["primary_url"], self.review)


if __name__ == "__main__":
    unittest.main()
