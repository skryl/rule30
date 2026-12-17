import unittest
from itertools import product

from research.two_reach.race_timing.two_reach_race_timing import collision, dimensions, gate_certificate, taps


class TimingTest(unittest.TestCase):
    def test_gate_certificate(self):
        gate_certificate()

    def test_scale(self):
        p, slots, depth = dimensions(0, 0, 1)
        self.assertEqual(p, 129280*4096)
        self.assertEqual(slots, 576*4096-8)
        self.assertEqual(depth, 19+4*p)
        p, slots, depth = dimensions(1, 9, 5)
        self.assertEqual(p, 129280*2**23)
        self.assertEqual(slots, 576*2**23*5-8)
        self.assertEqual(depth, 35+2*p*513)

    def test_timing_rays(self):
        for period in (2, 4, 6, 8, 10, 16, 24):
            rays, code = taps(period, 7)
            self.assertLess(rays[0], 0)
            self.assertGreater(rays[0], -2*period)
            self.assertTrue(all(i > j for i, j in zip(rays, rays[1:])))
            self.assertEqual(sorted(code), list(range(128)))
            for t, sample in enumerate(code):
                self.assertEqual(sample & 1, t % 2)
                for k in range(7):
                    self.assertEqual(((code[(t+2**k) % 128] ^ sample) >> k) & 1, 1)

    def test_physical_collision(self):
        for d, q, c, lo, hi in product(range(1, 66), range(2), range(2), range(2), range(8)):
            measured, start, end = collision(d, q, c, lo, hi)
            self.assertEqual(measured, q ^ c)
            if d % 2:
                self.assertEqual(end, start ^ (q == c))
        with self.assertRaises(ValueError):
            collision(0, 1, 1)


if __name__ == "__main__":
    unittest.main()
