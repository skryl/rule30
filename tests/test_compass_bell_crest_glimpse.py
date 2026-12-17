"""Unclocked two-cell Flare detection."""
import unittest

from research.compass_bell.crest_glimpse import compass_bell_crest_glimpse as g
from research.general.rule30.rule30 import words


class GlimpseTest(unittest.TestCase):
    def test_free(self):
        for w in words(6):
            r = g.scan(g.free(w), 128, backend="python")
            if w.startswith("1"):
                self.assertEqual((r.inner, r.triple, r.pair, r.edge, r.alarm),
                                 (0, 5, 5, 15, 29))
        for n in range(5):
            r = g.scan(g.free("1", n, "110"), 160, n, "python")
            self.assertEqual((r.edge, r.alarm), (15, 29+26*n))

    def test_wire(self):
        self.assertEqual(g.diagnostic("1011010", 2, "python"), (598, None, None))
        self.assertEqual(g.diagnostic("0011", 2, "python"), (None, 598, 598))
        with self.assertRaises(ValueError):
            g.diagnostic("0101", 2)

    def test_ribbon(self):
        for w in words(5):
            g.replay(w, "python")
        self.assertEqual(g.replay("0101", "python")[1].edge, 26)
        self.assertIsNone(g.replay("0011", "python")[1].edge)
        with self.assertRaises(ValueError):
            g.scan(g.free(), 0)


if __name__ == "__main__":
    unittest.main()
