import unittest

from prize_discrepancy import center_bits, drift, energy, path_bits, phase_bits, verify
from rule30 import Row


class PrizeDiscrepancy(unittest.TestCase):
    def test_independent_cone(self):
        n = 160
        rows = list(Row("1").cone(1-n, 1, n-1))
        bits, parities = center_bits(n), path_bits(n)
        for t in range(n):
            self.assertEqual((bits >> t) & 1, rows[t][n-1])
            r = 3 if t % 2 else 8
            p = 0
            if t >= r:
                s = (r+t)//2
                for u in range(s, t):
                    # Site u-t is the left input to the next gate.
                    p ^= rows[u][n+u-t] | rows[u][n+u-t+1]
                if t >= 20:
                    self.assertEqual((phase_bits(n) >> t) & 1, rows[s][n-1+r-s])
            self.assertEqual((parities >> t) & 1, p)

    def test_every_remainder(self):
        for n in range(1, 101):
            report = verify(n, min(n, 13))
            if n >= 20:
                self.assertLessEqual(abs(report.discrepancy - (-2 + 2*report.signed_drift)),
                                     (n-20) % 8)
        self.assertEqual(verify(16384, 128).discrepancy, -170)

    def test_all_short_window_sums(self):
        for n in range(1, 8):
            for bits in range(1 << n):
                signs = [1-2*((bits >> t) & 1) for t in range(n)]
                for h in range(1, n+1):
                    padded = [0]*(h-1) + signs + [0]*(h-1)
                    e = sum(sum(padded[i:i+h])**2 for i in range(n+h-1))
                    self.assertEqual(energy(bits, n, h), e)
                    self.assertLessEqual((h*sum(signs))**2, (n+h-1)*e)

    def test_boundaries(self):
        self.assertEqual((center_bits(0), path_bits(0), phase_bits(0), drift(0, 0)), (0,)*4)
        for f in center_bits, path_bits, phase_bits:
            with self.assertRaises(ValueError):
                f(-1)
        for bad in [(0, 0, 1), (0, 4, 0), (0, 4, 5), (16, 4, 1), (-1, 1, 1)]:
            with self.assertRaises(ValueError):
                energy(*bad)
