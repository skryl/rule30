"""A remote result loads a literal rank, above an independent word."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank as bank


class StripCompareOrderBridgeBankTest(TestCase):
    def test_contacts(self):
        self.assertEqual((bank.locate(0), bank.locate(1)), (30, 118))
        for low, bit in product((0, 1), repeat=2):
            case = bank.direct(bit, (low,))
            self.assertEqual(case[1:3], (105, 118))
            _, data, op = bank.verify(case, bit, (low,))
            self.assertEqual(int(op[0]), low)
            self.assertEqual(int(data[1]), bit ^ low)
            self.assertEqual(data[:16], data[16:32])

    def test_one_pin(self):
        for low in ((), (0,), (1,)):
            f, g = (bank.direct(bit, low) for bit in range(2))
            x, y = f[0], g[0]
            self.assertEqual((x.start, x.left, x.right), (1-28*f[1], bank.WEST, "0"))
            self.assertEqual((y.start, y.left, y.right), (x.start, x.left, x.right))
            self.assertEqual([i+x.start for i, (a, b) in
                              enumerate(zip(x.data, y.data, strict=True)) if a != b], [f[4]])
            _, a, u = bank.verify(f, 0, low, 82, "python")
            _, b, v = bank.verify(g, 1, low, 82)
            self.assertEqual(u, v)
            self.assertTrue(all(i != j for i, j in zip(a, b, strict=True)))

    def test_comparison(self):
        cases = [bank.comparison(a, b) for a, b in ((2, 1), (1, 2))]
        self.assertEqual([c[1] for c in cases], [2331, 2331])
        west = 26*cases[0][1]+cases[0][2]-1
        self.assertEqual(cases[0][0].data[:west], cases[1][0].data[:west])
        _, a, u = bank.verify(cases[0], 0)
        _, b, v = bank.verify(cases[1], 1)
        self.assertEqual(u, v)
        self.assertTrue(all(i != j for i, j in zip(a, b, strict=True)))

    def test_later_rank(self):
        for bit in (0, 1):
            _, t, records = bank.visit(bank.direct(bit))
            self.assertGreaterEqual(t, 4*105+8*117)
            self.assertEqual({(q, r) for q, r, _ in records},
                             set(product((0, 1), repeat=2)))
            self.assertEqual(len({q ^ r ^ z for q, r, z in records}), 1)
