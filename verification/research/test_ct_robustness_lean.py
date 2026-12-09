"""Check original finite-time path laws, independent budgets, and marked leakage."""
import unittest

if __package__:
    from .mathematical_lean_probe import check_source
else:
    from mathematical_lean_probe import check_source


class RobustnessProofs(unittest.TestCase):
    def test_actual_stopped_laws(self):
        check_source(self, "continuous_time/RobustnessCases.lean")
