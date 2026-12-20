from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_count import scans
from research.bobbin.relay.bobbin_relay_rail_twin_feedback import (
    Return, debit, endpoints, initial, port, returns, spent, start,
)


class TestTwinFeedback(TestCase):
    def test_operands_and_common_stock(self):
        short = initial(0, 1, 1, 1, 0, 1)
        base = initial(0, 1, 1, 1, 0, 3)
        self.assertTrue(base.data.endswith(short.data))
        for p, q in product((0, 1), repeat=2):
            row = initial(0, p, q, 1, 0, 3)
            self.assertEqual(int(row.data, 2) ^ int(base.data, 2), (1-p) | ((1-q) << 1))
            self.assertEqual((row[0], row[-1]), (1-p, 1-q))
            x = start(row)[1]
            self.assertEqual((x >> 2) & 1, p & q)
            self.assertEqual([z.contact for z in returns(x, 1, 0, 3)],
                             [1-(p & q), p & q, 1-(p & q)])

    def test_markers_and_intervention(self):
        for a, p, q in product((0, 1), repeat=3):
            k, j = 2, 1
            row = initial(a, p, q, k, j, 1)
            _, x = start(row)
            for v in (0, 1):
                y = (x & ~4) | (v << 2)
                self.assertEqual(endpoints(y, k, j),
                                 (132*k+57+(159+a)*j, debit(k, j)+(1-v)*k))
                self.assertEqual(returns(x, k, j, 1, (0, v)),
                                 [Return(port(k, j, 1), (1-v)*k, 1-v)])

    def test_repeated_returns(self):
        k, j = 2, 0
        x = start(initial(1, 1, 1, k, j, 3))[1]
        self.assertEqual([z.count for z in returns(x, k, j, 3)], [0, k, 0])
        self.assertEqual([z.count for z in returns(x, k, j, 3, (1, 1))], [0, 0, k])
        self.assertEqual([z.count for z in returns(x, k, j, 3, (2, 0))], [0, k, k])

    def test_against_full_inverse_steps(self):
        k, j = 1, 0
        row = initial(0, 0, 1, k, j, 2)
        size = len(row.data)
        x = start(row, "python")[1]
        y = scans(x, size, spent(k, j, 1)+1)
        ray = port(k, j, 1)
        self.assertEqual((y >> ray) & 1, 1)
        z = scans(y ^ (1 << ray), size, spent(k, j, 2)-spent(k, j, 1))
        observed = returns(x, k, j, 2, (1, 0))
        self.assertEqual((z >> port(k, j, 2)) & 1, observed[1].contact)
        self.assertEqual(observed[1].count, 1)

    def test_zero_degenerate_and_invalid(self):
        for bit in (0, 1):
            row = initial(0, bit, bit, 0, 0, 2)
            self.assertEqual([z.count for z in returns(start(row)[1], 0, 0, 2)], [0, 0])
        with self.assertRaises(ValueError):
            initial(0, 2, 1, 1, 0, 1)
        with self.assertRaises(ValueError):
            initial(0, 1, 1, 1, 0, 0)
        with self.assertRaises(ValueError):
            returns(1, 1, 0, 1, (3, 1))
        with self.assertRaisesRegex(ValueError, "marker"):
            returns(0, 1, 0, 1)
