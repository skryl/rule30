"""A finite reference table and direct post-alert sweeps."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_sweep as sweep


class SweepTests(unittest.TestCase):
    def test_comparator(self):
        for p, program in enumerate(sweep.KEY):
            for state, word in enumerate(program):
                for value in range(32):
                    target = next((i for i in range(5) if (value ^ word) >> i & 1), None)
                    self.assertEqual(sweep.inspect(p, state, value), target)

    def test_stream(self):
        bank = sweep.bank
        width = 1300
        mask = (1 << width)-1
        for p in range(2):
            x = bank.drive(bank.seed(width), p*bank.PULSE+'0'*49, mask)
            for i in range(200):
                q = 123+5*i
                self.assertEqual(x >> q & 31, sweep.KEY[p][min(i, 10)])
                y = x
                seen = 31
                for _ in range(6):
                    seen &= y >> (q-1)
                    y = bank.drive(y, '0', mask)
                self.assertEqual(seen, 0)
                x = bank.drive(x, '0', mask)

    def test_direct(self):
        for j, c in [(0, 0), (58, 1), (62, 1)]:
            hit = sweep.verify(j, c)
            self.assertEqual(hit.alert, 56+15*(1728-j-(j != 0)))
            self.assertLessEqual(hit.delay, 5)
            self.assertEqual(hit.new, hit.old ^ hit.control)
            self.assertEqual(hit.ray >= 135, j == 62)

    def test_reject(self):
        with self.assertRaises(ValueError):
            sweep.compact(3, 0)
        with self.assertRaises(ValueError):
            sweep.record(None, 0, top=102)


if __name__ == "__main__":
    unittest.main()
