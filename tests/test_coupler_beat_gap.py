import unittest

from research.coupler.beat.coupler_beat import bit, pin, prepare
from research.coupler.beat_gap.coupler_beat_gap import FAST, read, replay, verify


class GapTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = read()

    def test_full_certificate(self):
        self.assertEqual(verify(self.rows), (1736, 356, 2882))
        altered = self.rows.copy()
        altered[3] = FAST
        with self.assertRaises(AssertionError):
            verify(altered)

    def test_finite_perturbations(self):
        for d in (3, 4, 11, 22, 42, 56, 80):
            _, path = replay(self.rows, pin(d), d, 100)
            self.assertTrue(all(v < FAST for _, v in path))
            self.assertLess(path[-1][0], d)

    def test_fast_to_slow(self):
        word = "".join(str(bit(i)) for i in range(3, 23))
        row = prepare(word+str(1-bit(23))+"11100111000")
        _, path = replay(self.rows, row, 23, 120)
        self.assertEqual(path[:4], [(23, 1036), (24, 1035), (23, 1024), (30, 17)])
        self.assertTrue(all(v < FAST for _, v in path[3:]))
        self.assertEqual(path[-1], (-8, 2))
