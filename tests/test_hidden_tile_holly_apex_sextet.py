import os
import unittest

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, raw
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_sextet.hidden_tile_holly_apex_sextet import PINS, PROBES, capture, replay, stamp


class SextetTest(unittest.TestCase):
    def test_independent(self):
        for v in range(64):
            for j, site in enumerate(PINS):
                self.assertEqual(stamp(v) ^ stamp(v ^ (1 << j)), 1 << (site-656))

    def test_capture(self):
        hits = 0
        for v in range(64):
            answer, landing = capture(v)
            states = raw(load(word(v, 6)), 118)
            self.assertEqual(answer, int(states[-1] == ""))
            self.assertEqual(landing, 4 if answer else 12)
            hits += answer
        self.assertEqual(hits, 23)
        self.assertEqual(len(PROBES), 10)

    @unittest.skipUnless(os.getenv("APEX_SEXTET_FULL"), "longer raw Rule 30 samples")
    def test_all(self):
        for v in range(64):
            states = raw(load(word(v, 6)), 118)
            self.assertEqual(replay(v)[1], int(states[-1] == ""))


if __name__ == "__main__":
    unittest.main()
