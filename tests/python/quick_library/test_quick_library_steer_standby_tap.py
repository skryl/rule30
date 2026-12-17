import unittest

from research.quick_library.steer.quick_library_steer import bits
from research.quick_library.steer_standby_tap.quick_library_steer_standby_tap import paired, replay, seed


class Tap(unittest.TestCase):
    def test_unedited(self):
        for v in range(64):
            u = bits(v, 6)
            n = replay(u, 16)[1]
            if v % 2 == 0:
                self.assertEqual(n, 0)

    def test_pair(self):
        for w in ["", "1"*20, "1011100110111000"*23]:
            a, b = paired(False, w), paired(True, w)
            self.assertEqual([i-20 for i, (x, y) in
                              enumerate(zip(seed(a).data, seed(b).data)) if x != y], [4])
            self.assertEqual(replay(a, 128)[1:], (None, None))
            self.assertEqual(replay(b, 128)[1:], (1, 16))

    def test_delays(self):
        for z, n in [(1, 0), (5, 1), (37, 2), (0x9e6d, 8), (0x38e6e45, 11)]:
            self.assertEqual(replay(bits(z, 26)[2:])[1:], (n, max(18*n-2, 0)))
        self.assertEqual(replay("0", 1, "python")[1:], (0, 0))
        with self.assertRaises(ValueError):
            replay("1", 0)
        with self.assertRaises(ValueError):
            replay("2")
