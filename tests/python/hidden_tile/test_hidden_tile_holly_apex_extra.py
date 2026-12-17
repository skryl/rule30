import os
import unittest

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, raw
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_extra.hidden_tile_holly_apex_extra import (
    PERIOD, PROBES, START, command, geometry, layers, mark, mergers, path, replay,
)


class ExtraTest(unittest.TestCase):
    def test_layers(self):
        self.assertEqual(mergers(0), ((2, 0), (10, 8)))
        self.assertEqual(mergers(1), ((5, 1), (6, 0)))
        self.assertEqual(sum(a != b for k in range(19) for a, b in mergers(k)), 11)
        for k in range(24):
            self.assertEqual(geometry(command(k)), (6889, PERIOD))
            self.assertEqual({mark(k, v) for v in range(16)}, set(range(16)))
            if k >= 19:
                self.assertEqual(command(k), command(19))
        self.assertEqual(len(set(PROBES)), 56)
        self.assertTrue(all(395*k+417 <= b <= 395*k+423 for k, b in enumerate(PROBES)))

    def test_source(self):
        stop = (45, 0, 50, 138, 0, 0, 55, 75, 0, 133, 0, 70, 128, 65, 60, 0)
        for v in range(16):
            states = raw(load(word(v, 4)), 200)
            self.assertEqual(states.index("") if "" in states else 0, stop[v])
            for k, (phase, label) in enumerate(path(v, 32)):
                if k < 20:
                    self.assertEqual(layers()[k][label], states[45+5*k])
                self.assertEqual(phase == 5, states[45+5*k] == "")

    @unittest.skipUnless(os.getenv("APEX_EXTRA_FULL"), "long raw Rule 30 samples")
    def test_orbits(self):
        values = range(16) if os.getenv("APEX_EXTRA_FULL") == "all" else (3, 1)
        for v in values:
            states = raw(load(word(v, 4)), 140)
            self.assertEqual(replay(v)[1], [START+PERIOD*k+2109 for k in range(20)
                                            if not states[45+5*k]])


if __name__ == "__main__":
    unittest.main()
