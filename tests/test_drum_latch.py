import unittest

from research.drum.latch.drum_latch import install, replay


class DrumLatchTests(unittest.TestCase):
    def test_sustained_feedback(self):
        for n in (0, 1, 7):
            for b in (0, 1):
                _, count, bits, trials = replay(n, b, 4)
                self.assertEqual(count, 4*(8+5*n))
                self.assertEqual(bits, [b, 1-b, b, 1-b])
                self.assertEqual(trials, 4*(n+1))

    def test_common_west(self):
        a = install(1, 0, 2)
        b = install(1, 1, 3)
        for i in range(a.start, 0):
            self.assertEqual(a[i], b[i])

    def test_arbitrary_tails(self):
        for b in (0, 1):
            raw = replay(1, b, 2)
            scalar = replay(1, b, 2, "python", "101", "1101")
            self.assertEqual(raw[1:], scalar[1:])

    def test_bad_inputs(self):
        for args in ((-1, 0, 1), (0, 2, 1), (0, 0, 0)):
            with self.assertRaises(ValueError):
                install(*args)
