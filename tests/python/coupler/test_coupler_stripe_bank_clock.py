import unittest

from research.coupler.stripe_bank import coupler_stripe_bank_clock as clock


class ClockLoadTests(unittest.TestCase):
    def test_rows(self):
        for width in (1, 2):
            _, rows = clock.rows(width)
            self.assertEqual(rows, clock.rows(width, "python")[1])
            self.assertEqual(len(rows), 1 << width)
            last = max(s for s, _ in rows.values())
            ref = list(clock.bank.reference(2*last, last))
            for bits, (s, x) in rows.items():
                self.assertEqual(tuple(x[k] for k in clock.TAPS[:width]), bits)
                self.assertEqual(x.left, clock.bank.WEST)
                self.assertEqual(x.right, "0")
                self.assertEqual(x.start, 1)
                self.assertEqual(int(x.data[::-1], 2), ref[s])
                self.assertEqual(len(x.data), 2*(last+4))

    def test_common_address(self):
        for n in (1, 2):
            for m in range(n-1, 2):
                _, report = clock.experiment(n, m)
                self.assertEqual(len(report), (1 << n)*((1 << n)-1)//2)
                self.assertEqual(report, clock.experiment(n, m, "python")[1])

    def test_shift(self):
        for s, x in clock.rows()[1].values():
            _, actual = clock.trace(x, 118, 11, 32, "python")
            seed = clock.Row("", 1, left=clock.bank.WEST)
            _, expected = clock.trace(seed, 118, s+11, 32)
            self.assertEqual(expected, actual)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            clock.rows(3)
        with self.assertRaises(ValueError):
            clock.experiment(2, 0)
        with self.assertRaises(AssertionError):
            clock.compare({0: [(0,)*4]*12, 1: [(0,)*4]*12}, 8)
