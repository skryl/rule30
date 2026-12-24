import unittest
from itertools import product

from research.coupler.stripe_bank import coupler_stripe_bank_query as query


class RegisterQuery(unittest.TestCase):
    def test_literal_pins(self):
        for bits in [(), (0,), (1,)]:
            base = query.layout(bits, 0, 0, 0)
            j = query.TAPS[len(bits)]
            for a, h, b in product((0, 1), repeat=3):
                row = query.layout(bits, a, h, b)
                self.assertEqual(row.data[:-3], base.data[:-3])
                self.assertEqual([row[r] for r in range(j-2, j+1)], [a, h, b])
                self.assertEqual(row.left, query.bank.WEST)
                self.assertEqual(row[j+1], 0)

    def test_scalar(self):
        for w in [(), (0,), (1,)]:
            _, pulse, traces = query.check(w, "python")
            self.assertEqual(len(traces), 8)
            self.assertEqual(pulse, 0 if not w else 1-w[0])
            span = 4 << len(w)
            for a, h, b in traces:
                self.assertEqual(traces[a, h, b][2*span], (a == pulse) & (h | b))

    def test_replay(self):
        for bits in product((0, 1), repeat=2):
            _, pulse, traces = query.check(bits)
            self.assertEqual(pulse, bits[0])
            self.assertEqual(len(traces), 8)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            query.western((0, 0, 1))
        with self.assertRaises(ValueError):
            query.layout((), 0, 0, 2)
