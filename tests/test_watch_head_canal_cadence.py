from unittest import TestCase

from research.watch_head_canal.cadence.watch_head_canal_cadence import INPUTS, check, check_local, separation


class Cadence(TestCase):
    def test_local(self):
        for w in INPUTS:
            check_local(w)

    def test_turns(self):
        for k in (0, 1, 2, 8, 32):
            for w in INPUTS:
                r = check(k, w)
                self.assertGreaterEqual(r.writes, k)
                if "1" in w[::2]:
                    self.assertEqual(r.turn, 6+7*k+7*(w == "011"))
                    self.assertEqual(r.first, 180+129*separation(k))
                else:
                    self.assertIsNone(r.first)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            check(-1, "010")
        with self.assertRaises(ValueError):
            check(1, "0111")
