"""The compact physical command and arithmetic addressing law."""

import unittest
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag import (
    compact, halt_cell, number, observe, tables,
)
from research.general.orbits.orbits import sample


class TestTag(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rules = ("1",)
        cls.rows = [compact(cls.rules, 0, b) for b in (0, 1)]

    def test_stop_or_append(self):
        for b, (row, bias) in enumerate(self.rows):
            t, site = halt_cell(bias, 1)
            self.assertEqual((t, site), (199258, 199666))
            self.assertEqual(sample(row, [(t, site, 1)], "auto")[1], [str(b)])
            result = observe(row, bias, self.rules)[1]
            self.assertEqual(result.front, number("1" if b else ""))
            self.assertEqual(result.rear_bits, (1,))

    def test_layout(self):
        (x, b), (y, c) = self.rows
        self.assertEqual(b, c)
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual((len(x.data), len(y.data)), (249804, 249804))

    def test_low_first_code(self):
        self.assertEqual([number(s) for s in ("", "0", "1", "00", "10", "01", "11")],
                         list(range(1, 8)))

    def test_indexing(self):
        # Abstract arithmetic over a small eight-rule family, not a physical run.
        rules = ("001000000000", "000100000000", "10000000", "01000000",
                 "001000000000", "00100000000100000000", "", "")
        for length in range(5):
            add, rotate = tables(rules, length)
            for letters in product("01", repeat=length):
                w = "".join(letters)
                for phase, word in enumerate(rules):
                    for b in "01":
                        token = 8*number(b+w)+phase
                        q, r = divmod(token, 16)
                        self.assertEqual(q+add[r], number(w+(word if b == "1" else "")))
                        self.assertEqual(rotate[r], (phase+1) % 8)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            number("012")
        with self.assertRaises(ValueError):
            compact(("1",), 1, 0)
        with self.assertRaises(ValueError):
            tables((), 1)


if __name__ == "__main__":
    unittest.main()
