import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_retest import (
    Reading, SIZE, append, base, dates, exact, observe, pair, payment,
)


class CounterRetestTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [pair(b) for b in (0, 1)]

    def test_retest_changed_rear(self):
        for b, row in enumerate(self.rows):
            with self.subTest(b=b):
                s = observe(row, 786, 2, 1, 3)[1]
                self.assertEqual(s, Reading(0, 0, b, 1-b, tuple((1-b)*k for k in range(4))))

    def test_replace_contact_only_on_diagnostic_copy(self):
        row = self.rows[0]
        original = observe(row, 786, 2, 1, 3)[1]
        for v in (0, 1):
            s = observe(row, 786, 2, 1, 3, force=v)[1]
            self.assertEqual(s.new_zero, original.new_zero)
            self.assertEqual(s.counts, tuple(k*v for k in range(4)))
        self.assertEqual(observe(row, 786, 2, 1, 3)[1], original)

    def test_same_western_stock(self):
        lo, hi = self.rows
        self.assertEqual(lo.start, hi.start)
        self.assertEqual(lo.left, hi.left)
        self.assertEqual(len(lo.left), SIZE)
        self.assertEqual(lo.data[:278-lo.start], hi.data[:278-hi.start])

    def test_first_zero_stays_zero(self):
        row, bias = exact(0, 0, 0, 1)
        s = observe(row, bias, 0, 1, 1, backend="python")[1]
        self.assertEqual(s, Reading(0, 1, 0, 1, (0, 1)))
        self.assertEqual(s, observe(row, bias, 0, 1, 1)[1])

    def test_two_decrements(self):
        row = append(base(0, 0, 1, 0, 30), 2)
        self.assertEqual(observe(row, 785, 2, 2, 1)[1], Reading(0, 0, 0, 1, (0, 1)))

    def test_negative_balance(self):
        row = append(base(0, 0, 1, 0, 31), 2)
        with self.assertRaisesRegex(ValueError, "rear underflow"):
            observe(row, 786, 1, 2, 1)

    def test_dates(self):
        for m in range(3):
            d, k, r = 18790, 3, 2
            (t, p), (s, q) = dates(d, m, k, r)
            u = d+1791+SIZE*m
            self.assertEqual(t, 28+(1 << u)-15*payment(m)-3)
            self.assertEqual(s, 28+(1 << (u+1+SIZE*k))-15*payment(m)-4-15*(11*k+r)-1)
            self.assertLess(t, s)
            self.assertEqual(t-p, 6623+SIZE*m)
            self.assertEqual(s-q, 6707+SIZE*(m+k))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            dates(18790, 0, 1, 2)
        with self.assertRaises(ValueError):
            observe(self.rows[0], 786, 2, 1, 3, force=2)
        with self.assertRaises(ValueError):
            payment(-1)


if __name__ == "__main__":
    unittest.main()
