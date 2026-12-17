import unittest

from research.hidden_tile.drum.hidden_tile_drum import MARK, cold, replay, seed, strip


class DrumTest(unittest.TestCase):
    def test_period(self):
        for t in range(91):
            self.assertNotIn(MARK, strip(t, 0, 17))
            for j in range(13):
                self.assertEqual(cold(t + 7, j), cold(t, j + 1))
                self.assertEqual(cold(t + 1, j),
                                 cold(t, j - 1) ^ (cold(t, j) | cold(t, j + 1)))

    def test_single_site(self):
        for m in range(4):
            a, b = seed(m, 0), seed(m, 1)
            self.assertEqual((a.left, a.right), (b.left, b.right))
            self.assertEqual([i for i in range(-80, 130) if a[i] != b[i]], [13 * m + 26])

    def test_trials(self):
        self.assertEqual(replay(0, backend="python")[1].first, 182)
        for m, z in ((1, "101"), (5, "1" * 190), (8, "001111010" * 19)):
            out = replay(m, z)[1]
            self.assertEqual(out.tests, "0" * m + "1")
            self.assertEqual(out.masked_pair, "11")
            self.assertEqual(out.opening_pair, "01")
            self.assertEqual(out.first, 91 * m + 182)
            self.assertEqual(out.injected, out.first)

    def test_two_low_launches(self):
        from research.general.orbits.orbits import sample
        from research.general.rule30.rule30 import Row
        for t, j in ((786, 18), (7090, 15)):
            self.assertEqual(cold(t, j), 1)
            row = Row("0100010", j, strip(t, j - 13, 13)[::-1])
            end = 7 * (j + t // 7) - t
            samples = sample(row, [(r, -4, 5) for r in range(end + 1)])[1]
            self.assertEqual(samples.index(MARK), end)
