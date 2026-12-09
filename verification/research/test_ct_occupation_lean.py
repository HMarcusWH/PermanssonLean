"""Check time-weighted occupation and typed regime and quotient semantics."""
import unittest

if __package__:
    from .mathematical_lean_probe import check_source
else:
    from mathematical_lean_probe import check_source


class CalendarOccupationProofs(unittest.TestCase):
    def test_actual_class_occupations(self):
        check_source(self, "continuous_time/OccupationCases.lean")
