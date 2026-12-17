import random
import unittest

from research.compass_bell_seven_sound.rivet_free.compass_bell_aperture_seven_sound_rivet_free import (
    LOUD, MUTE, Contact, bits, board, replay,
)
from research.compass_bell_seven_sound.rivet_loop.compass_bell_aperture_seven_sound_rivet_loop import LEFT, WEST
from research.general.rule30.rule30 import Row


class TestFree(unittest.TestCase):
    def test_layout(self):
        w = "0010111"
        x = board(w)
        self.assertEqual((x.start, x.left, x.right), (-4046, LEFT, "0"))
        self.assertEqual(x.data, WEST[::-1]+"0"+w)
        self.assertEqual([x[i] for i in range(2, 2+len(w))], list(map(int, w)))
        self.assertEqual(bits(0, 0), "")

    def test_pairs(self):
        for z, a, b in ((14, 0, 0), (0, 0, 1), (78, 1, 0), (8, 1, 1)):
            r = replay(board(bits(z, 6)), 25)
            self.assertEqual(r.contacts, (Contact(20, a, b, (1-a)*b),))
            self.assertEqual(r.markers, (12, 25))
            self.assertEqual(r.alarm, None if (1-a)*b else 25)
            self.assertEqual(r.missing, r.alarm)

    def test_single_difference(self):
        p, q = board(bits(LOUD, 168)), board(bits(MUTE, 168))
        self.assertEqual((p.start, p.left, p.right), (q.start, q.left, q.right))
        self.assertEqual([p.start+i for i, (a, b) in enumerate(zip(p.data, q.data)) if a != b],
                         [165])

    def test_late(self):
        r = replay(board(bits(LOUD, 168)), 700)
        self.assertEqual(r.markers, tuple(range(12, 650, 13)))
        self.assertEqual(r.highs, r.markers[:-1])
        self.assertEqual(r.missing, 649)
        self.assertEqual(r.alarm, 649)
        self.assertEqual(r.contacts, tuple(Contact(26*j+20, 0, 1, 1) for j in range(24))
                         + (Contact(644, 0, 0, 0),))

    def test_permanent_example(self):
        r = replay(board(bits(MUTE, 168)), 7500)
        self.assertEqual(r.markers, tuple(range(12, 7501, 13)))
        self.assertEqual(r.highs, r.markers)
        self.assertIsNone(r.alarm)
        self.assertIsNone(r.missing)
        self.assertTrue(all(c.high for c in r.contacts))

    def test_diagnostics(self):
        x = board(bits(LOUD, 168))
        self.assertIsNone(replay(x, 649, (644, 3)).alarm)
        for i in (1, 3):
            for j in range(24):
                r = replay(x, 649, (26*j+20, i))
                self.assertEqual((r.alarm, r.missing), (26*j+25, 26*j+25))
        for z in (8, 78):
            self.assertIsNone(replay(board(bits(z, 6)), 25, (20, 1)).alarm)

    def test_unrestricted_east(self):
        rng = random.Random(321)
        for _ in range(120):
            s = board(f"{rng.getrandbits(112):0112b}")
            r = replay(Row(s.data, s.start, s.left, f"{rng.getrandbits(17):017b}"), 349)
            self.assertEqual(r.markers, tuple(range(12, r.through+1, 13)))
            self.assertEqual(r.alarm, r.missing)
            self.assertEqual(r.highs, r.markers if r.alarm is None else r.markers[:-1])
            for c in r.contacts:
                self.assertEqual(c.high, (1-c.a)*c.b)

    def test_exact_cone(self):
        x = board(bits(LOUD, 168))
        r = replay(x, 77)
        rows = list(x.cone(-4, 3, 77))
        seen = tuple(i for i, v in enumerate(rows) if v[:4] in
                     ((0, 0, 0, 0), (0, 0, 0, 1), (1, 0, 0, 0)))
        self.assertEqual(r.markers, seen)
        self.assertTrue(all(v[1] or v[2] or v[4] for v in rows))
        for c in r.contacts:
            self.assertEqual((c.a, c.b), (rows[c.time][5], rows[c.time][7]))

    def test_reject(self):
        for z, length in ((1, 5), (64, 5), (-2, 5), (0, -1)):
            self.assertRaises(ValueError, bits, z, length)
        self.assertRaises(ValueError, board, "0102")
        self.assertRaises(ValueError, replay, board(""), -1)
        self.assertRaises(ValueError, replay, board(""), 50, (51, 1))
