import unittest
from itertools import product

from research.forward_loom.cycle.forward_loom_cycle import HOLD, Report, frames, pair, replay


class CycleTests(unittest.TestCase):
    def test_geometry(self):
        p = list(frames("01011"))
        self.assertEqual(len(p), 6)
        self.assertEqual(p[0], p[2])
        self.assertEqual(p[2], HOLD*3)
        self.assertEqual(p[1], p[3])
        self.assertEqual(p[1], p[5])
        self.assertNotEqual(p[3], p[4])
        self.assertTrue(all(len(s) == 27 for s in p))

    def test_small(self):
        self.assertEqual(replay(""), Report(0, 0, 5, 22))
        self.assertEqual(replay("0"), Report(1, 1, None, None))
        self.assertEqual(replay("011011"), Report(2, 2, 41, 238))
        for n in range(5):
            for w in product("01", repeat=n):
                b = "".join(w)
                self.assertEqual(replay(b), replay(b, (1 << 379)-1))

    def test_contacts(self):
        for k, n in ((0, 0), (1, 4), (4, 3), (9, 6)):
            on, off = pair(k, n, 0xA415C6003B8629)
            self.assertEqual(on.first_gap, 54*k+130)
            self.assertIsNone(off.first_gap)

    def test_late(self):
        for k in (1, 4, 10):
            self.assertEqual(replay("00"*k).first_gap, 108*k+22)
            self.assertIsNone(replay("0"+"1"*k).first_gap)


if __name__ == "__main__":
    unittest.main()
