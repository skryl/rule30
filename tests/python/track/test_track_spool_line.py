"""Through the singleton boundary, phase changes, empty tape and false alarm."""
import unittest

from research.track.spool.line import banks, first, flag, load, stop, trial


class MixedLine(unittest.TestCase):
    def test_thresholds(self):
        for d in range(3):
            for b in (0, 1):
                previous = -1
                for e, index, tape, phase in trial(d, b, 1):
                    self.assertLess(previous, index)
                    previous = index
                    k, y = divmod(e, 2)
                    self.assertEqual(not tape, not b and k >= stop(d))
                    self.assertEqual(phase == 4, bool(b or k <= d+1 or k == stop(d)-1))
                    n, m, fixed = banks(d, k)
                    self.assertLessEqual(m, 2*n)
                    self.assertEqual(len(tape), ((48 if y else 16)*(fixed+n*b)
                                                 + (12 if y else 8)*m*(1-b)))

    def test_mark(self):
        for z in (52, 102, 252):
            for b in (0, 1):
                x = load(b, z)
                for t in (0, 2, 7, 41, 95, 196):
                    row = x.run(t)
                    for candidate in range(2, z+61, 10):
                        self.assertEqual(flag(row, t, candidate), candidate == z)

    def test_first(self):
        for z in (32, 82, 252):
            deadline = 3*(z-12)
            self.assertEqual(first(0, z), deadline)
            self.assertEqual(first(1, z), deadline+125)
            self.assertEqual(first(0, z, False), deadline)
            self.assertIsNone(first(1, z, False))
            for t in (6, deadline//12*6, deadline-6):
                self.assertEqual(first(1, z, False, (t, 0)), deadline)
                repaired = first(0, z, False, (t, 1))
                self.assertTrue(repaired is None or repaired > deadline)


if __name__ == "__main__":
    unittest.main()
