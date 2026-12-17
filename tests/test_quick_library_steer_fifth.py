from itertools import product
import unittest

from research.quick_library.steer_fifth.quick_library_steer_fifth import nor, replay, seed


class Fifth(unittest.TestCase):
    def test_delays(self):
        for j in range(2, 80):
            for w in ("", "010110110111"):
                _, tick, alarm = replay(j, w)
                self.assertEqual(tick+3, alarm)
        self.assertEqual(replay(5002, "00111")[1:], (15000, 15003))
        self.assertEqual(replay()[1:], (None, None))
        self.assertEqual(replay(2, "11", "python")[1:], (0, 3))

    def test_jitter(self):
        for suffix, visit in [("00000000", 1), ("10000000", 3),
                              ("10010000", 4), ("10001000", 5)]:
            self.assertEqual(replay(4, suffix)[1], 5*visit)

    def test_gate(self):
        for k, a, b, w in product([0, 1, 11, 1000], [0, 1], [0, 1], ["", "010011010"]):
            self.assertEqual(nor(k, a, b, w)[1], int(not (a or b)))
            _, tick, _ = replay(5*k+4, f"1{a}{b}1"+w)
            self.assertEqual(tick, 15*k+(15 if a or b else 20))

    def test_bad(self):
        with self.assertRaises(ValueError):
            seed(1)
        with self.assertRaises(ValueError):
            nor(1, 1, 3)
        with self.assertRaises(ValueError):
            seed(None, "1")
