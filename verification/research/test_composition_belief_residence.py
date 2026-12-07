"""Exhaustive neutral physical-word comparisons for the R5a event contract."""
from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from verification.research.composition.belief_residence_trace import evaluate, check_trace


def literal(mode, T, m, word):
    # Independent specification: enumerate literal contiguous blocks, or
    # select the earliest target observation and test only that block.
    if mode == "retryable":
        return any(all(word[i:i + m + 1]) for i in range(T + 1))
    first = next((i for i, x in enumerate(word) if x), None)
    return (first is not None and first <= T and
            len(word[first:first + m + 1]) == m + 1 and
            all(word[first:first + m + 1]))


class BeliefResidenceTraceTests(unittest.TestCase):
    def test_complete_bounded_words(self):
        count = 0
        for h in range(7):
            for T in range(h + 1):
                m = h - T
                for word in product((False, True), repeat=h + 1):
                    for mode in ("retryable", "first_entry"):
                        want = literal(mode, T, m, word)
                        self.assertIs(evaluate(mode, T, m, word), want)
                        self.assertTrue(check_trace(mode, T, m, word, want))
                        self.assertFalse(check_trace(mode, T, m, word, not want))
                        count += 1
        self.assertEqual(count, 3076)

    def test_retry_first_entry_separator(self):
        word = [True, False, True, True]
        self.assertTrue(evaluate("retryable", 2, 1, word))
        self.assertFalse(evaluate("first_entry", 2, 1, word))

    def test_time_zero_and_absorbed_success(self):
        for mode in ("retryable", "first_entry"):
            self.assertTrue(evaluate(mode, 0, 0, [True]))
            self.assertFalse(evaluate(mode, 0, 0, [False]))
            self.assertTrue(evaluate(mode, 1, 1, [True, True, False]))
            self.assertFalse(evaluate(mode, 0, 1, [True, False]))

    def test_malformed_subjects_rejected(self):
        for args in (("endpoint", 0, 0, [True]),
                     ("retryable", False, 0, [True]),
                     ("retryable", 0, True, [True, True]),
                     ("retryable", 0, -1, []),
                     ("retryable", 7, 0, [True] * 8),
                     ("retryable", 1, 0, [True]),
                     ("retryable", 0, 0, [1]),
                     ("retryable", 0, 0, None)):
            with self.assertRaises(ValueError):
                evaluate(*args)
        with self.assertRaises(ValueError):
            check_trace("retryable", 0, 0, [True], 1)


if __name__ == "__main__":
    unittest.main()
