import unittest

from research.double_relay_bobbin_track.beam import double_relay_bobbin_track_beam as beam
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import encode, latch


class BeamTests(unittest.TestCase):
    def test_generated(self):
        for b in "01":
            p = beam.schedule("1", ("00000"+b, ""), 6)
            self.assertEqual([r[2] for r in p.prior], [1, 0, 0, 0, 0, 0])
            self.assertEqual(beam.handoff(p, backend="python"),
                             (int(b), "west" if b == "1" else "east"))
            self.assertEqual(beam.handoff(p, flip=True, backend="python"),
                             (1-int(b), "east" if b == "1" else "west"))

    def test_same_appointment(self):
        # No differences in any of the six previous contacts.
        a = beam.schedule("0000000", ("",), 6)
        b = beam.schedule("0000001", ("",), 6)
        self.assertEqual((a.tick, a.prior), (b.tick, b.prior))
        self.assertEqual(beam.handoff(a), (0, "east"))
        self.assertEqual(beam.handoff(b), (1, "west"))

    def test_latch_cut(self):
        rules = latch("010").program.rules
        p = beam.schedule(encode("0"), rules, 20, enabled=None)
        self.assertTrue(p.armed)
        self.assertEqual(p.tick, 6291450)
        self.assertEqual([k for k, item in enumerate(p.prior) if item[2]], [0, 10])
        self.assertEqual(beam.handoff(p), (1, "west"))
        self.assertEqual(beam.handoff(p, flip=True), (0, "east"))
        late = beam.schedule(encode("0"), rules, 20, enabled=None, loss=lambda j: 3 if j == 0 else 0)
        self.assertEqual(late.tick, p.tick+3*(1 << 22))
        self.assertEqual(beam.handoff(late), (1, "west"))
        # An ordinary raw tape with the first two highs and no third high.
        low = beam.schedule("1"+"0"*9+"1"+"0"*10, rules, 20, enabled=None)
        self.assertTrue(low.armed)
        self.assertEqual(beam.handoff(low), (0, "east"))
        self.assertEqual(beam.handoff(low, flip=True), (1, "west"))

    @unittest.skipUnless(beam.EXE.is_file(), "make orbit_fast")
    def test_literal_orbit(self):
        a = beam.prepare("1", ("000001", ""), 6)
        self.assertEqual((a.tick, a.port), (378, 16595))
        f = beam.replay(a, repeats=3)
        self.assertEqual((f.head, f.first, f.orientation, f.period, f.repeats),
                         (1, 56851, (0, "down"), 1024, 3))
        q = beam.replay(a, flip=True)
        self.assertEqual((q.head, q.first, q.orientation), (0, None, None))

    @unittest.skipUnless(beam.EXE.is_file(), "make orbit_fast")
    def test_block_keeps_head(self):
        a = beam.prepare("1", ("000001", ""), 6, enabled=False)
        f = beam.replay(a, backend="scalar")
        self.assertEqual((f.head, f.first, f.orientation), (1, None, (1, "across")))
        with self.assertRaises(ValueError):
            beam.replay(a, flip=True)

    def test_invalid(self):
        for keyword in (dict(loss=lambda k: -1), dict(enabled=None), dict(n=-1)):
            with self.assertRaises(ValueError):
                beam.prepare("0", ("",), 6, **keyword)
        with self.assertRaises(ValueError):
            beam.schedule("0", ("",), 21)


if __name__ == "__main__":
    unittest.main()
