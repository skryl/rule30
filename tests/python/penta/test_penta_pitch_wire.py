"""Tests for the one-bit-per-site Pitch return clock."""
import unittest

from research.compass.four_signed.compass_four_signed import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta.pitch.penta_pitch import offset, raw
from research.penta.pitch_wire.penta_pitch_wire import paint, replay, tick, unfolded


class Wire(unittest.TestCase):
    def test_clock(self):
        for D in (3, 4, 13, 120):
            P = 21*D
            data = paint(P, -400, 1800)
            for t in range(1000):
                live = {x: (u, lead) for x, u, lead in data if -200 <= x <= 100}
                self.assertLessEqual(sum(lead for _, lead in live.values()), 1)
                self.assertEqual(len(data), len({q.position for q in data}))
                for k in range(10):
                    u, lead = live.get(-18*k-1, (-1, False))
                    self.assertEqual(u == 0, (t-39*k-8) % P == 0)
                    self.assertEqual(u == 0 and lead, t == 39*k+8)
                data = tick(data)

    def check(self, D, N, bits, mask="1"):
        result = replay(D, N, bits, mask)
        highs = [k for k, b in enumerate(bits) if b == mask[k % len(mask)] == "1"]
        self.assertEqual(result.launches, [(39*k+8, -18*k-1) for k in highs])
        target = [D*(k+N) for k in highs]
        self.assertEqual(result.accepted, [(39*m, -18*m-1) for m in target])
        self.assertEqual([m for m, v in enumerate(result.outputs) if v == "1"], target)
        self.assertEqual(result.outputs, unfolded(D, N, bits, mask))
        return result

    def test_jam(self):
        dense = self.check(3, 1, "1"*25)
        self.assertGreater(dense.maximum, 8)
        self.check(4, 3, "1011110001101")
        self.check(5, 2, "1111100011001", "1001")
        self.check(13, 1, "0000000")
        self.check(4, 1, "")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build both fast runners")
    def test_pitch(self):
        R = 6
        k = offset(R, True, 0, 0)
        _, s, _ = raw(R, 1, 1, False)
        self.assertEqual((k, s[k]), (12, "1"))
        r = self.check(20*R, R, s[:k+1], "0"*k+"1")
        self.assertEqual(r.launches, [(476, -217)])
        self.assertEqual(r.accepted, [(84240, -38881)])

    def test_bad(self):
        for args in ((2, 1, "1"), (3, 0, "1"), (3, 1, "x"), (3, 1, "1", "")):
            with self.assertRaises(ValueError):
                replay(*args)
