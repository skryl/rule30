import os
import unittest

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, raw
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_quint.hidden_tile_holly_apex_quint import (
    ARRIVE, OFFSETS, PERIOD, PROBES, START, certificates, path, replay, stamp,
)


class QuintTest(unittest.TestCase):
    def test_initial_patch(self):
        for v in range(32):
            for j, site in enumerate(OFFSETS):
                self.assertEqual(stamp(v) ^ stamp(v ^ (1 << j)), 1 << site)
        self.assertEqual(len(set(ARRIVE)), 13)
        self.assertEqual(len(certificates()[2]), 32)

    def test_dates(self):
        seen = []
        for v in range(32):
            tape = raw(load(word(v, 5)), 560)
            phases = path(v, 13)
            seen.append(phases.index(5) if 5 in phases else None)
            for k, i in enumerate(phases):
                self.assertEqual(i == 5, tape[56+42*k] == "")
        self.assertEqual([seen.count(i) for i in (0, 1, 5, 6, None)], [1, 12, 3, 1, 15])
        self.assertLess(PROBES[-1], PERIOD)

    @unittest.skipUnless(os.getenv("APEX_QUINT_FULL"), "long raw Rule 30 samples")
    def test_orbits(self):
        for v in range(32):
            tape = raw(load(word(v, 5)), 308)
            self.assertEqual(replay(v)[1], [START+PERIOD*k+2109 for k in range(7)
                                            if not tape[56+42*k]])


if __name__ == "__main__":
    unittest.main()
