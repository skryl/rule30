import unittest
from random import Random

from research.quick.mixer_beat.quick_mixer_beat import RHYTHM, WORD, delay, replay, reports


class MixerBeatTests(unittest.TestCase):
    def test_slots(self):
        for k in range(30):
            with self.subTest(k=k):
                t = 102 + 108*k
                r = replay(delay(k), 3779)
                self.assertEqual(r.hits, tuple(range(t, 3780, 108)))
                self.assertEqual(r.operands[:k+1], "0"*k+"1")
                self.assertEqual(r.column[85:90], WORD[-5:])
                self.assertEqual(r.column[t-5:t+1], WORD)
                self.assertEqual(r.column[:t], (RHYTHM*35)[:t])

    def test_visible(self):
        self.assertEqual(len(RHYTHM), 108)
        self.assertFalse(reports(RHYTHM*3))
        self.assertEqual(reports(WORD), (5,))
        self.assertEqual(reports("001"+WORD*2), (8, 14))

    def test_open(self):
        rng = Random(3728)
        for n in (0, 8, 64, 520, 1024):
            patch = delay(29)[:16] + "".join(rng.choices("01", k=n))
            for tail in ("1", "0001", "10111001011"):
                replay(patch, 1320, tail)

    def test_independent(self):
        x = delay(0)
        self.assertEqual(replay(x, 430).column, replay(x, 430, backend="python").column)

    def test_invalid(self):
        for k in (-1, 30):
            with self.assertRaises(ValueError):
                delay(k)
        with self.assertRaises(ValueError):
            replay("0"*16, 800)
