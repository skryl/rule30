import unittest
from itertools import product

from research.coupler.stripe_halo.coupler_stripe_halo import compare, history, install, replay


class HaloTests(unittest.TestCase):
    def test_one_cell(self):
        for k in (0, 3, 13):
            rows = [install(k, b, q, "01101") for b, q in product(range(2), repeat=2)]
            for i in range(1, 4):
                changed = [j for j in range(-5, len(rows[0].data)+7) if rows[i][j] != rows[0][j]]
                expected = [j for j, bit in zip((24*k+82, 24*k+85), (i//2, i % 2)) if bit]
                self.assertEqual(changed, expected)

    def test_common_appointments(self):
        for k, payload in ((0, ""), (1, "1"), (7, "0010011")):
            late = []
            for b, q in product(range(2), repeat=2):
                _, t, gaps, branches = replay(k, b, q, payload, extra=72)
                late.append(gaps)
                self.assertEqual(t, 12*k+50)
                self.assertEqual(gaps[1]-gaps[0], 2*(b | q))
                self.assertEqual(gaps[2]-gaps[1] == 2, bool(b | q))
                self.assertTrue(min(branches) > 0)
            self.assertEqual(len({g[0] for g in late}), 1)
            self.assertEqual(len({g[1] for g in late}), 2)

    def test_scalar(self):
        for b, q in product(range(2), repeat=2):
            row = install(0, b, q, "01")
            _, raw, _ = history(row, 54, "auto")
            ref = row.cone(0, len(row.data)+58, 54)
            self.assertEqual(raw, ["".join(map(str, r[:len(s)])) for r, s in zip(ref, raw)])

    def test_distinct_histories(self):
        for depth in (0, 3, 17):
            self.assertEqual(compare(6, depth), 6)
