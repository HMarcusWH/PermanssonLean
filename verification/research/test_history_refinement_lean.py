import unittest

from history_lean_probe import verify


class QuotientProofs(unittest.TestCase):
    def test_stable_partition_and_marked_transport(self):
        ns = "PermanssonResearch.HistorySemantics."
        verify(self, [ns+"RegimeTransport", ns+"LayeredRefinement"],
               [ns+n for n in ("exists_stable_round","stablePartition_fixed","deterministic_factor",
                               "quotientEquiv","coarse_intertwines","markedValue_transport",
                               "coarse_future_expect","backward_coarsest")])
