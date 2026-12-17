from itertools import product
from unittest import TestCase

from research.copper.duo.copper_duo import replay, source, tail_at

BITS = tuple(product((0, 1), repeat=2))


class TestCopperDuo(TestCase):
    def test_all_four_schedules(self):
        for n in (0, 1, 3, 25, 100):
            k = 9+4*n
            ref, times, stride = source(n, 0, 0)
            self.assertEqual(len(times), k+1)
            self.assertTrue(all(s < t for s, t in zip(times, times[1:])))
            self.assertEqual(stride % 2, 1)
            self.assertEqual((1+stride*times[-1]) % (1 << (k+301)), 0)
            for a, b in BITS:
                self.assertEqual(source(n, a, b), (ref[:-2]+str(a)+str(b), times, stride))
        self.assertEqual(source(0, 1, 1)[1][-1], 341321)

    def test_actual_taps(self):
        for k in (9, 13):
            tail = tail_at(k)
            quiet = replay(1, 1, tail)[1]
            for a, b in BITS:
                _, key, first = replay(a, b, tail)
                self.assertEqual(key ^ quiet, ((1-a) << 30) | ((1-b) << 28))
                self.assertEqual(first, None if a and b else 72)
                if k == 9:
                    self.assertEqual(replay(a, b, tail, "python")[1:], (key, first))

    def test_all_reassignments(self):
        for tail in (tail_at(9), "0000"+"101001"*12, "1"*75):
            for (a, b), (u, v) in product(BITS, repeat=2):
                first = replay(a, b, tail, retarget=(u, v))[2]
                self.assertEqual(first, None if u and v else 72)

    def test_invalid(self):
        for args in ((-1, 0, 0), (0, 2, 0), (0, 0, 3)):
            with self.assertRaises(ValueError):
                source(*args)
        with self.assertRaises(ValueError):
            replay(0, 1, "0001")
        with self.assertRaises(ValueError):
            replay(0, 1, "1", retarget=(0, 2))
