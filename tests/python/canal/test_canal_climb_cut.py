import unittest

from research.canal.climb_cut.canal_climb_cut import delay, install, minimum, replay, tight_period


class ClimbCutTests(unittest.TestCase):
    def test_last_twelve(self):
        self.assertEqual(max((delay(p), p) for p in range(1, 626)), (11, 286))
        for p in range(93, 626):
            self.assertEqual(delay(p), delay(p + 533*18))

    def test_blank(self):
        for n in (0, 1, 3, 40):
            self.assertEqual(replay(n, "0")[1], 107*n+93)

    def test_phase_and_shortening(self):
        for backend in ("python", "auto"):
            for n, period, m in ((0, "1", 89), (1, "01", 199), (3, "01101001", 410)):
                self.assertEqual(replay(n, period, backend)[1], m)
                x = install(n, period)
                self.assertNotEqual(x[m], int(period[(m-1) % len(period)]))
                for i in range(m+1, m+301):
                    self.assertEqual(x[i], int(period[(i-1) % len(period)]))

    def test_optimal_periodic(self):
        p = tight_period(2)
        self.assertEqual(int("".join(p[i % 286] for i in range(21, 21+286))[::-1], 2),
                         0x14a082a22696e8a80269de6d4748bf09d0336b27f3becdb84bb2c1f09a96d988bc335fec)
        self.assertEqual(replay(2, p, "python")[1], 10)
        for n in (2, 3, 10, 40):
            period = tight_period(n)
            self.assertEqual(replay(n, period)[1]+len(period), 107*n+82)

    def test_invalid(self):
        for p in (0, -7):
            with self.assertRaises(ValueError):
                delay(p)
        with self.assertRaises(ValueError):
            minimum(2, "")
        with self.assertRaises(ValueError):
            tight_period(1)
