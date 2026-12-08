"""Replay complete-menu candidates including negative value, absent blind and absent policy."""
from copy import deepcopy
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "apps/permansson/application-successor/src"))

from permansson_app.errors import AppError
from test_composition_belief_feasibility_provider import fixture, request
from test_x1_normalized_literal_mutation import check_axioms, semantic_rejection
from verification.research.composition.complete_belief import propose_complete
from verification.research.composition.complete_belief_emit import MODULE, emit_complete_belief


class CompleteBeliefEmitTests(unittest.TestCase):
    def test_law_swap_and_missing_provider(self):
        raw = request(fixture(horizon=1, reward=0))
        provider = propose_complete(raw)
        wrong = deepcopy(provider)
        # The first tied action disperses the law, the second keeps the initial atom.
        self.assertNotEqual(wrong["terminal_joint_law"], ["1", "0", "0"])
        wrong["terminal_joint_law"] = ["1", "0", "0"]
        for receipt in (wrong, None):
            with self.subTest(receipt=receipt is None), self.assertRaises(AppError):
                emit_complete_belief(raw, receipt)

    def test_full_menu_reference_receipt(self):
        path = ROOT / "apps/permansson/application-successor/src/permansson_app/data/examples/belief_tree.v1.json"
        raw = json.loads(path.read_bytes())
        receipt = propose_complete(raw)
        self.assertEqual((receipt["optimal_expected_terminal_reward"],
                          receipt["best_blind_action_sequence_reward"],
                          receipt["value_of_observation_history"]), ("55/64", "3/4", "7/64"))
        self.assertEqual(receipt["terminal_joint_law"], ["55/64", "9/64"])
        source, meta = emit_complete_belief(raw, receipt)
        self.assertIn("((55 : ℚ) / (64 : ℚ))", source)
        self.assertIn(MODULE + ".selected_terminal", meta["theorem_qualified_names"])

    def test_live_complete_belief(self):
        def run(path, text):
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)

        cases = [(False, False, "actual_blind"), (True, True, "no_legal_sequence"),
                 (False, True, "no_legal_policy")]
        with tempfile.TemporaryDirectory(prefix="complete-belief-") as tmp:
            for i, (reveal, mixed, expected) in enumerate(cases):
                with self.subTest(reveal=reveal, mixed=mixed):
                    raw = request(fixture(reveal=reveal, mixed=mixed))
                    source, meta = emit_complete_belief(raw, propose_complete(raw))
                    names = meta["theorem_qualified_names"]
                    self.assertIn(MODULE + "." + expected, names)
                    proc = run(Path(tmp) / f"Complete{i}.lean", source)
                    self.assertEqual(proc.returncode, 0, proc.stdout)
                    check_axioms(proc.stdout, names)
                    if i == 0:
                        # The immediate-menu recurrence assigns zero to a dead end.
                        # Assert that incorrect value against the very same reflected input.
                        extra = ["namespace " + MODULE, "open PermanssonResearch.Composition",
                                 "theorem dead_end_is_zero : completeRootValue obsInput options reward prior 2 "
                                 "= some 0 := by",
                                 "  have hv : completeRootValue obsInput options reward prior 2 = some (-1) "
                                 ":= by decide +kernel",
                                 "  rw [hv]", "  clear hv", "  norm_num", "end " + MODULE]
                        path = Path(tmp) / "WrongComplete.lean"
                        wrong = run(path, source + "\n".join(extra) + "\n")
                        off = len(source.splitlines())
                        self.assertTrue(semantic_rejection(wrong.returncode, wrong.stdout,
                                                           (off + 3, off + 7), path), wrong.stdout)


if __name__ == "__main__":
    unittest.main()
