import unittest

from research.penta.equal.penta_equal import halts
from research.penta.equal_retry.penta_equal_retry import cases
from research.penta.equal_trio.penta_equal_trio import LAGS, flips, points, replay, spatial


class Trio(unittest.TestCase):
    def test_edits(self):
        h = 3800, 5312948
        a, b, c = points(h)
        self.assertEqual(flips(h, (1, 1, 1)), [])
        self.assertEqual(flips(h, (0, 0, 0)), [a])
        self.assertEqual(flips(h, (0, 1, 0)), [a, b, c])
        self.assertEqual(flips(h, (0, 0, 1)), [a, c])

    def test_all_trajectories(self):
        results = list(replay())
        self.assertEqual(len(results), 25)
        for _, raw, state, _, word in results:
            self.assertEqual(word == "1", halts(raw) ^ (state == "000"))

    def test_only_final_high(self):
        for _, x, _, h in cases():
            if h is None:
                continue
            t, a = points(h)[-1]
            kept = spatial(x, h, (0, 0, 1))
            lost = spatial(x, h, (0, 0, 0))
            self.assertTrue(kept)
            self.assertTrue(all(u == t and a-2*LAGS[-1] <= i < a for u, i in kept))
            self.assertEqual(lost, kept+[(t, a)])


if __name__ == "__main__":
    unittest.main()
