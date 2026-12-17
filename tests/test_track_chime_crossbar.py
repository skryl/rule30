from itertools import product
import unittest

from research.track_chime.crossbar.track_chime_crossbar import deadline, digits, extra, install, marker, outcome, replay


class CrossbarTests(unittest.TestCase):
    def test_lengths(self):
        self.assertEqual(len(digits(0, 0, 0)), 195657)
        for m in range(6):
            self.assertEqual((73+1024*extra(m)) % 12, 9)
            self.assertEqual(extra(m+1), 4*extra(m))
            self.assertLess(marker(m), deadline(m))

    def test_disjoint(self):
        base = install(0, 0, 0, 0)
        for a, b in product(range(2), repeat=2):
            row = install(0, 0, a, b)
            self.assertEqual((row.start, row.left, row.right), (117, base.left, base.right))
            diff = [117+i for i, pair in enumerate(zip(row.data, base.data)) if pair[0] != pair[1]]
            self.assertEqual(diff, [167]*a+[171]*b)

    def test_logical(self):
        for m, a, b in product(range(2), repeat=3):
            self.assertEqual(outcome(m, a, b), bool(a*b))

    def test_causal(self):
        for a, b in product(range(2), repeat=2):
            self.assertEqual(replay(0, 0, a, b)[1], 557 if a*b else None)
            self.assertEqual(replay(0, 0, a, b, force=1-a*b)[1], None if a*b else 557)

    def test_farther(self):
        self.assertGreater(replay(0, 2, 1, 1)[1], 557)
        self.assertIsNone(replay(0, 2, 1, 0)[1])


if __name__ == "__main__":
    unittest.main()
