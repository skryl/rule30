import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import (
    recurring, replay,
)
from research.general.orbits.orbits import EXE


class SelectBankVoteDepthTests(unittest.TestCase):
    def test_short(self):
        _, scans = replay(1, count=1, backend="python")
        v, = scans
        self.assertEqual((v.start, v.p, v.delay, v.side), (4096, 0, 2, 1))
        self.assertEqual((v.old, v.raw, v.new), (0, 1, 0))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the extended replay")
    def test_depths(self):
        _, scans = replay(0, count=8)
        self.assertEqual([v.depth for v in scans], [5, 9, 5, 11, 5, 9, 5, 13])
        self.assertTrue(all(v.new == v.old ^ v.p for v in scans))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the extended replay")
    def test_reuse(self):
        _, _, runs, mask = recurring()
        self.assertEqual([v.start for v in runs], [8192, 40960, 73728])
        self.assertEqual([v.depth for v in runs], [7, 7, 7])
        self.assertEqual(mask, 1)
        self.assertTrue(all(v.new != v.old for v in runs))
