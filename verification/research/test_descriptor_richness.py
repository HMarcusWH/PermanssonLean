"""Finite exact marginal and pathwise examples separating optional richness."""
from fractions import Fraction as F
import unittest


def law(rows, start, time):
    current = tuple(F(x == start) for x in range(len(rows)))
    for _ in range(time):
        current = tuple(sum(p*row[y] for p,row in zip(current,rows)) for y in range(len(rows)))
    return current


class RichnessControls(unittest.TestCase):
    def test_decorative_unreachable_variation(self):
        rows = ((1,0),(0,1))
        basin = (0,)
        laws = {law(rows,x,t) for x in basin for t in range(4)}
        self.assertEqual(laws, {(1,0)})
        self.assertNotIn(law(rows,1,1), laws)

    def test_missing_original_basin_start(self):
        rows = ((1,0),(0,1))
        basin = (0,)
        witness_starts = (0,1)
        self.assertNotEqual(law(rows,0,1), law(rows,1,1))
        self.assertFalse(all(s in basin for s in witness_starts))

    def test_time_zero_only_variation(self):
        rows = ((1,0),(1,0))
        self.assertNotEqual(law(rows,0,0), law(rows,1,0))
        self.assertEqual({law(rows,x,t) for x in (0,1) for t in (1,2,3)}, {(1,0)})

    def test_fair_reset_chain(self):
        fair = (F(1,2),F(1,2))
        rows = (fair,fair)
        self.assertEqual({law(rows,x,t) for x in (0,1) for t in (1,2,3)}, {fair})
        self.assertNotEqual(law(rows,0,0), fair)

    def test_mixed_absorbing_classes_vs_pathwise_richness(self):
        rows = ((1,0),(0,1))
        limits = [law(rows,x,1) for x in (0,1)]  # Each path is constant.
        self.assertFalse(any(min(row)>0 for row in limits))
        self.assertEqual(tuple((a+b)/2 for a,b in zip(*limits)), (F(1,2),F(1,2)))

    def test_meaningful_constant_fixed_point(self):
        self.assertEqual([law(((1,),),0,t) for t in (0,1,100)], [(1,)]*3)

    def test_periodic_positive_time_separation(self):
        rows = ((0,1),(1,0))
        self.assertNotEqual(law(rows,0,1), law(rows,0,2))
        # From either point the time-zero-inclusive occupation over a period is fair.
        for x in (0,1):
            self.assertEqual(tuple((a+b)/2 for a,b in zip(law(rows,x,0),law(rows,x,1))),
                             (F(1,2),F(1,2)))
