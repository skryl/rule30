import unittest

from research.coupler.fresh_speed.coupler_fresh_speed import PAIR, expected, program, replay, setup


class SpeedTests(unittest.TestCase):
    def test_residues(self):
        for n in range(36, 96):
            for state in range(4):
                checks = expected(n, 7, state//2, state%2)
                self.assertEqual(checks[-4], (39*n, -18*n, 24, PAIR[state]))

    def test_ordinary(self):
        for n in (36, 53, 76):
            for a in (0, 1):
                for b in (0, 1):
                    value = a ^ b
                    got = replay(n, 6, a, b, east="001001011100001")
                    self.assertEqual(got[1:], (str(a), str(b), PAIR[2*b+value]))

    def test_common(self):
        first = setup(41, 7, 0, 0)
        last = setup(41, 7, 1, 1)
        self.assertEqual(first.data[:-24], last.data[:-24])
        self.assertEqual(replay(41, 7, 1, 1, "python")[1:], ("1", "1", PAIR[2]))

    def test_low(self):
        with self.assertRaises(ValueError):
            program(35)
