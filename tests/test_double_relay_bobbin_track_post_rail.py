import unittest

from research.double_relay_bobbin_track.post_rail.double_relay_bobbin_track_post_rail import Reach, check, limits, obstruction, replay


class RailTests(unittest.TestCase):
    def test_exhaustive(self):
        for d in range(7):
            k = 2*d+1
            for west in range(1 << k):
                x = west | (3 << k)
                self.assertEqual(check(x, k, d), (west == 0, west < 2))

    def test_odd(self):
        for r in range(6, 15):
            original = replay(r, 1)
            for odd in (3, 5):
                later = replay(r, odd)
                self.assertEqual(later.gap, original.gap)
                self.assertEqual(later.editable, original.editable)
                self.assertLess(2*later.delay, 3*(later.departure-later.editable))
        self.assertEqual(replay(6, 1), Reach(64, 61, 8, 3, 4))

    def test_tuned(self):
        retries = tuple(obstruction(1600, 31))
        self.assertTrue(retries)
        self.assertTrue(all(q >= 3 and q % 2 == 1 for _, _, q in retries))
        self.assertTrue(any(i > 1500 for i, _, _ in retries))

    def test_reject(self):
        with self.assertRaises(ValueError):
            replay(1, 2)
        with self.assertRaises(ValueError):
            limits(4, 3)
        with self.assertRaises(ValueError):
            check(5, 2, 1)


if __name__ == "__main__":
    unittest.main()
