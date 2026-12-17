import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import (COUNT, DEMO, FULL_COST, LENGTH, PROBES,
                                       START, detect, pattern, replay, table)


class LongBeaconTests(unittest.TestCase):
    def test_sparse(self):
        w = pattern()
        self.assertEqual(len(w), 146969)
        self.assertEqual(len(PROBES), COUNT)
        self.assertEqual(COUNT+7, 379)
        self.assertEqual(detect(w), (0,))
        for k, p in enumerate(PROBES):
            self.assertEqual(w[p], "1")
            self.assertTrue(395*k+417 <= p <= 395*k+423)
        self.assertGreaterEqual(COUNT*395, FULL_COST+5-(2161+9*43639))
        self.assertEqual(detect("0"*23+w, dense=True), (23,))
        self.assertEqual(detect(w[:-1]), ())
        self.assertEqual(detect(w[:PROBES[-1]]+"0"+w[PROBES[-1]+1:]), ())

    def test_geometry(self):
        self.assertEqual(table("15b3d9779d3b51ff"), DEMO)
        for c in range(2424, 2525):
            self.assertLessEqual(LENGTH+START, 13790+63*c)
            self.assertLessEqual(2918+23*c, 395*COUNT)
        with self.assertRaises(ValueError):
            replay(-1)
        with self.assertRaises(ValueError):
            replay(0, ((1, 2),))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_physical_map(self):
        live = replay(1)
        silent = replay(0)
        self.assertEqual(live.phases, (1, 5))
        self.assertEqual(silent.phases, (0, 1))
        self.assertEqual(live.hits, (FULL_COST+START,))
        self.assertEqual(silent.hits, ())
        self.assertGreater(silent.candidates, 0)
