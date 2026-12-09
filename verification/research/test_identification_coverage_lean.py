"""Compile the selected partial-observation, identification, and sampling-law proofs."""
import unittest

if __package__:
    from .mathematical_lean_probe import check_source
else:
    from mathematical_lean_probe import check_source


class MathematicalReceiptTests(unittest.TestCase):
    def test_examples_and_transitive_axioms(self):
        check_source(self, "identification/SemanticCases.lean")
