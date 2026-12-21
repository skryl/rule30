from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twenty_three_crystal_dial as dial


class CrystalDialTest(unittest.TestCase):
    def test_pins(self):
        self.assertEqual([dial.pin(k) for k in range(8)], [6, 7, 10, 13, 14, 16, 19, 23])
        self.assertEqual([dial.pin(k, dial.PULSE) for k in range(8)],
                         [1, 2, 4, 8, 9, 12, 15, 19])
        with self.assertRaises(ValueError):
            dial.pin(-1)
        with self.assertRaises(ValueError):
            dial.pin(0, "01")

    def test_encoded(self):
        for k in range(5):
            for a, b in product((0, 1), repeat=2):
                _, values = dial.chain(k, a, b)
                self.assertEqual(values, [(a + 2*b + j) % 4 for j in range(5)])

    def test_wire(self):
        for k in range(4):
            u, v, sign, _ = dial.wire(k)
            self.assertLess(u, v)
            for a, b in product((0, 1), repeat=2):
                initial = int(dial.board(k, a, b).data, 2)
                static = int(dial.board(k, 0, 0).data, 2)
                self.assertEqual(initial ^ static, (a << u) | (b << v))
                _, taps = dial.read(k, a, b)
                self.assertEqual(taps, f"{b}{b ^ a ^ sign}"*2)

    def test_three_raw_inputs(self):
        for k in range(4):
            u, v, _, _ = dial.wire(k)
            late, sa, sb, sc = dial.signs(k)
            self.assertEqual(dial.due(k), (12 << k) + late)
            for a, b, c in product((0, 1), repeat=3):
                row = dial.panel(k, (a, b), c)
                base = dial.panel(k, (0, 0))
                self.assertEqual(int(row.data, 2) ^ int(base.data, 2),
                                 (a << u) | (b << (v+1)) | (c << (v+2)))
                _, got = dial.vote(k, a, b, c)
                self.assertEqual(got, str(c ^ sc ^ ((a ^ sa) & (b ^ sb)))*2)
        self.assertEqual(dial.signs(1), (0, 0, 0, 0))

    def test_mixed_product(self):
        for k in (0, 1, 2):
            for m in range(6):
                date = dial.product_date(k, m)
                self.assertTrue(dial.due(k) <= date <= dial.due(k)+m)
                _, bit = dial.product(k, m)
                self.assertEqual(bit, 1)
        _, bit = dial.product(0, 3, epoch=2)
        self.assertEqual(bit, 1)

    def test_carry(self):
        for a, b, c, d in product((0, 1), repeat=4):
            _, stages = dial.add(a, b, c, d, runs=2)
            x = a+b+c
            for lo, carry, neighbor, hi, end in stages:
                self.assertEqual((lo, carry), (x % 2, x // 2))
                self.assertEqual(neighbor, d ^ (a & b & c))
                self.assertEqual(hi, d ^ carry)
                self.assertEqual(end, hi ^ (neighbor | carry))
                self.assertEqual(lo + 2*hi + 4*end, x + 2*d)


if __name__ == "__main__":
    unittest.main()
