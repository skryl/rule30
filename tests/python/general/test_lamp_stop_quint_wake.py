"""Literal gates, underflow, all periodic phases and later one-site interventions."""

from itertools import product
import unittest

from research.general.lamp_stop import quint_wake as wake
from research.general.orbits.orbits import EXE, sample


def gate_row(n, index):
    return "".join(str((g >> index) & 1) for g in range(n))


class Wake(unittest.TestCase):
    def test_three_variable_functions(self):
        for b, i in product(range(2), range(4)):
            row = wake.live(0, b, i)
            for k in (0, 1, 4, 7):
                _, result = wake.gates(row, 90*k, -30*k, backend="python")
                self.assertEqual(result, gate_row(256, 4*b+(i+k) % 4))

    def test_silent_stock_and_station(self):
        stock = wake.rail(0, "")
        self.assertIsNone(wake.alarm(stock, 1400, backend="python")[1])
        for m, b, i in product((0, 1, 4, 9), range(2), range(4)):
            row = wake.live(m, b, i)
            _, t, pins = wake.alarm(row, 180*m+8)
            self.assertEqual((t, pins), (180*m+4, f"{b}{i & 1}"))
            _, high = sample(row, [(t, 352, 1), (t, 402, 1)])
            self.assertEqual(high, [str((i >> 1) ^ (m & 1)), str(b & (i == (3 ^ ((m & 1) << 1))))])

    def test_direct_operand_sites(self):
        fields = set()
        for g, b, c in product(range(16), range(2), range(2)):
            row = wake.load(24, g, b, c)
            left = row.start
            self.assertEqual((row[left+9], row[left+20]), (b, c))
            self.assertEqual(len(row.data), 252)
            self.assertLessEqual(wake.MASKS[g].bit_count(), 3)
            self.assertEqual(int(row.data[::-1], 2) ^ wake.MASKS[g] ^ (b << 9) ^ (c << 20),
                             wake.TEMPLATE)
            fields.add((row.left, row.right))
        self.assertEqual(len(fields), 1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the complete opcode sweep")
    def test_programmable_launch(self):
        for g, b, c in product(range(16), range(2), range(2)):
            m = 24+g % 3
            row = wake.load(m, g, b, c)
            value = (g >> (2*b+c)) & 1
            self.assertEqual(wake.alarm(row, 180*m+8)[1:], (180*m+4, f"{b}{value}"))
            _, rounds = wake.visit(row, 1440, 60*m-480, 8)
            for k, bits in enumerate(rounds):
                self.assertEqual(bits, gate_row(16, 2*b+(value ^ (k & 1))))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the four-phase launch sweep")
    def test_full_launch(self):
        for g, b, c in product(range(16), range(2), range(2)):
            row = wake.full(38, g, b, c)
            phase = (wake.INDEX_BITS >> (2*(4*g+2*b+c))) & 3
            self.assertEqual(phase & 1, (g >> (2*b+c)) & 1)
            self.assertLessEqual(wake.EXTRA[g].bit_count(), 2)
            patch = wake.PATCH[b][phase]
            _, raw = sample(row, [(6840, 0, len(patch))])
            self.assertEqual(raw[0], patch)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for three-operand launches")
    def test_independent_three_bit_plates(self):
        for b, c, d in product(range(2), repeat=3):
            carry = (b+c+d) // 2
            total = (b+c+d) % 2
            for make, pin, expected in [
                (wake.triple, 19, c+2*(1-total)),
                (wake.majority, 15, carry+2*(1-d)),
                (wake.adder, 30, carry+2*total),
            ]:
                row = make(38, b, c, d)
                base = make(38, 0, 0, 0)
                delta = int(row.data[::-1], 2) ^ int(base.data[::-1], 2)
                self.assertEqual(delta, (b << 9) | (c << 20) | (d << pin))
                self.assertEqual(tuple(row[row.start+k] for k in (9, 20, pin)), (b, c, d))
                patch = wake.PATCH[b][expected]
                _, raw = sample(row, [(6840, 0, len(patch)), (7200, -120, len(patch))])
                self.assertEqual(raw, [patch, patch])

    def test_later_single_cell(self):
        for b, i in product(range(2), range(4)):
            row = wake.live(0, b, i)
            for site, phase, age in [(62, 1-(b & ((i+3) & 1)), 10), (66, b, 12)]:
                change = (270, -90+site)
                _, out = wake.visit(row, 270+90*age, -90-30*age, 8, flip=change)
                for j, bits in enumerate(out):
                    self.assertEqual(bits, gate_row(16, 2*b+(phase ^ (j & 1))))


if __name__ == "__main__":
    unittest.main()
