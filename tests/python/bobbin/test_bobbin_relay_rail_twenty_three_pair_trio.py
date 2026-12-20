import unittest
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_trio import (
    NEXT, WIDTH, install, observe, pin, probe, reference,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_five import compose


class TestTrio(unittest.TestCase):
    def replay(self, word, counted, *, period="0", extra=0):
        row = install(word, counted, period=period)
        full = word+(period*extra)[:extra]
        for j, b in enumerate(full):
            self.assertEqual(row[pin(counted, j)], int(b))
        _, seen = observe(row, len(full), counted)
        self.assertEqual(seen, reference(full, counted))
        return row

    def test_symmetric_group(self):
        tables = {"012"}
        tables.update(NEXT)
        tables.update(compose(x, y) for x, y in product(NEXT, repeat=2))
        self.assertEqual(len(tables), 6)

    def test_all_three_bit_inputs(self):
        for bits in map("".join, product("01", repeat=3)):
            for counted in (True, False):
                with self.subTest(bits=bits, counted=counted):
                    self.replay(bits, counted)

    def test_unsigned_edits(self):
        bits = "001110011110"
        for counted in (True, False):
            row = self.replay(bits, counted)
            for j, b in enumerate(bits):
                new = bits[:j]+str(1-int(b))+bits[j+1:]
                other = install(new, counted)
                self.assertEqual((row.start, row.left, row.right),
                                 (other.start, other.left, other.right))
                self.assertEqual(int(row.data, 2) ^ int(other.data, 2), 1 << -pin(counted, j))
                _, run = observe(row, len(bits), counted, flips=[(0, pin(counted, j))])
                self.assertEqual(run, reference(new, counted))

    def test_untouched_periodic_supply(self):
        for counted in (True, False):
            row = self.replay("1000001", counted, period="10011", extra=50)
            self.assertEqual(len(row.left), WIDTH[counted]*5)
            self.assertEqual(probe(counted, 0), (4, -16, 1))
            self.replay("", counted, extra=18)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install("0", period="")
        with self.assertRaises(ValueError):
            install("102")


if __name__ == "__main__":
    unittest.main()
