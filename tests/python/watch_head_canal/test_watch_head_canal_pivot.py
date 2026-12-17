import unittest
from itertools import product

from research.watch_head_canal.duplex.watch_head_canal_duplex import replay
from research.watch_head_canal.octet.watch_head_canal_octet import raw
from research.watch_head_canal.pivot.watch_head_canal_pivot import controls, missing, pivot_scan, verify_source


class PivotTest(unittest.TestCase):
    def test_raw(self):
        for n in range(12):
            verify_source(n)

    def test_scan(self):
        shifts = (1, 2, 4, 8, 16, 32, 64, 127, 256)
        for h in range(1, 8):
            for half in product(range(2), repeat=h):
                for jump in range(1, h+1):
                    if h % jump == 0:
                        plan = pivot_scan(half, shifts, jump)
                        self.assertLess(plan.steps, h//jump)
                        self.assertGreaterEqual(len(plan.exposed), 2)

    def test_station(self):
        n = 3
        for p in range(n+1):
            passing = controls(missing(n, p), p)
            v = replay(1, 0x15, passing)
            e = replay(1, 0x15, passing, head=True)
            self.assertEqual((v.ray, v.registers, v.first_loss), (4979, (0,)*5, None))
            self.assertEqual((e.registers, e.first_loss, e.first_alarm), ((1,)*5, 9928, 9929))
            pos = controls(raw(n), p)
            self.assertEqual(replay(1, 0x14, pos).first_loss, 9928)
            self.assertIsNone(replay(1, 0x14, pos, head=True).first_loss)
            for i in range(n):
                decoy = controls(raw(n, i), p)
                self.assertIsNone(replay(1, 0x14, decoy).first_loss)
                self.assertEqual(replay(1, 0x14, decoy, change=(i+1, 0)).first_loss, 9928)


if __name__ == "__main__":
    unittest.main()
