import os
import unittest

from research.general.grid_revisit import grid_revisit_majority_dual as dual


class DualTests(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_DOCK") and dual.shift.EXE.is_file(),
                         "set RULE30_SHIFT_DOCK=1 with orbit_fast built for detector replay")
    def test_two_stations(self):
        x = dual.replay((1,), 1)
        self.assertEqual((x.station, x.tick, x.alarm), (34805, 3989, 228647))
        self.assertEqual((x.trigger, x.extra), ((2769, 33586), (2767, 33581)))
        self.assertEqual(x.ordinary, dual.Read(1, 1, 1))
        self.assertEqual(x.changed, x.ordinary)
        self.assertEqual(x.repaired, dual.Read(2, 1, 0))
        self.assertEqual(x.both, dual.Read(2, 0, 1))
