"""Coarsest stable partition and independent checker discriminators."""
from copy import deepcopy
import unittest

from test_history_signature import protocol, produce, check


class Refinement(unittest.TestCase):
    def test_one_horizon_equality_fails_at_longer_horizon(self):
        s = protocol(("a","b","z0","z1"))
        for rows in s["rows"].values():
            rows["a"] = [["0","z0","1"]]
            rows["b"] = [["0","z1","1"]]
            rows["z1"] = [["1","z1","1"]]
        r = produce(s)
        self.assertTrue(r["equal_signature"])
        self.assertFalse(any("a" in b and "b" in b for b in r["classes"]))
        self.assertTrue(check(s,r))
        s["horizon"] = 2
        self.assertEqual(produce(s)["max_tv"], "1")

    def test_missing_successor_label(self):
        s = protocol()
        del s["rows"]["treat"]["b"]
        with self.assertRaises(ValueError):
            produce(s)

    def test_unstable_partition(self):
        s = protocol()
        s["rows"]["treat"]["b"] = [["1","b","1"]]
        r = produce(s)
        r["classes"] = [["a","b"]]
        self.assertFalse(check(s,r))

    def test_reject_stable_but_nonminimal_split(self):
        s = protocol()
        r = produce(s)
        self.assertEqual(r["classes"], [["a","b"]])
        r["classes"] = [["a"],["b"]]
        self.assertFalse(check(s,r))

    def test_wrong_quotient_class_masses(self):
        s = protocol()
        s["rows"]["treat"]["a"] = [["0","a","1/2"],["1","b","1/2"]]
        good = produce(s)
        for field in ("quotient_rows","laws"):
            bad = deepcopy(good)
            bad[field]["treat"][0][0] = "1"
            self.assertFalse(check(s,bad))
    def test_property_depends_on_a_hidden_mark(self):
        s = protocol()
        s["rows"]["treat"]["a"] = [["0","a","1/2"],["1","b","1/2"]]
        good = produce(s)
        # Erasing a mark preserves a successor-state description but changes the property.
        state_masses = [edge[1:] for edge in s["rows"]["treat"]["a"]]
        s["rows"]["treat"]["a"][1][0] = "0"
        self.assertEqual(state_masses, [edge[1:] for edge in s["rows"]["treat"]["a"]])
        collapsed = produce(s)
        self.assertEqual(good["laws"]["treat"][0][1], "1/2")
        self.assertEqual(collapsed["laws"]["treat"][0][1], "0")
        # Even with the new subject hash, the old property value is false.
        good["subject_sha256"] = collapsed["subject_sha256"]
        self.assertFalse(check(s,good))

    def test_incomplete_comparison_image(self):
        s = protocol()
        s["readouts"]["b"] = "r2"
        r = produce(s)
        self.assertEqual(r["comparison_image"], [0,1])
        for bad in ([0], [False,True]):
            r["comparison_image"] = bad
            self.assertFalse(check(s,r))
