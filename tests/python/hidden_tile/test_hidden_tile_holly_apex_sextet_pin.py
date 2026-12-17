import os
import unittest

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, raw
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_sextet_pin.hidden_tile_holly_apex_sextet_pin import CONTEXT, certificate, live, receive, replay


class PinTest(unittest.TestCase):
    def test_socket(self):
        for context in CONTEXT:
            for b in range(2):
                self.assertTrue(certificate(context, b))

    def test_source(self):
        delivered = set()
        for v in range(64):
            context, b = live(v)
            delivered.add((context, b))
            self.assertEqual(b, int(not raw(load(word(v, 6)), 118)[-1]))
        self.assertEqual(delivered, {(493, 0), (493, 1), (506, 0)})

    @unittest.skipUnless(os.getenv("APEX_SEXTET_PIN_FULL"), "longer raw Rule 30 samples")
    def test_orbits(self):
        for context in CONTEXT:
            for b in range(2):
                receive(context, b)
        for v in range(64):
            b = live(v)[1]
            self.assertEqual(replay(v)[1], b)
            self.assertEqual(replay(v, True)[1], 1-b)


if __name__ == "__main__":
    unittest.main()
