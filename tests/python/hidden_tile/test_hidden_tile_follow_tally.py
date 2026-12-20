"""A running signed tally reaches an unbounded bank and a local residue gate."""

from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_tally import WIDTH, install, replay


def answer(n):
    n %= 4
    return f"{int(n != 0)}{n//2}{1-n%2}"


class Tally(unittest.TestCase):
    def test_all_operations(self):
        for op, enable, c in product("HN01", "01", range(2)):
            d = 1-c
            bit = {"0": 0, "1": 1, "N": c, "H": d}[op]
            delta = int(enable)*(2*d-1)
            r = replay(1, 0, c, op, enable)
            self.assertEqual(tuple(x[2] for x in r.cells), (d, bit))
            self.assertEqual((r.balance, r.output), (delta, answer(delta)))
            self.assertEqual(r.contact, 14411-34*delta)
            self.assertEqual(r.bank_count, 431-delta)

    def test_gate(self):
        for a in range(4):
            z = replay(1, 0, 1, "N", "1", a, backend="packed", check_bank=(a == 1))
            self.assertEqual(z.output, answer(a-1))
            self.assertEqual(replay(1, 0, 1, "N", "1", a).output, z.output)

    def test_slots(self):
        ref = install(0, 1, 1, "NNN", "111")
        for op, enable in product("HN01", "01"):
            row = install(0, 1, 1, "N"+op+"N", "1"+enable+"1")
            edge = -1737-WIDTH-row.start
            self.assertEqual(row.data[:edge-WIDTH], ref.data[:edge-WIDTH])
            self.assertEqual(row.data[edge:], ref.data[edge:])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_full_bank_and_one_cell(self):
        h = replay(1, 0, 1, "NHN0", "1110", check_bank=True)
        g = replay(1, 0, 1, "NHN0", "1110", flip=1, check_bank=True)
        self.assertEqual(h.cells[:2], g.cells[:2])
        self.assertEqual((h.balance, h.contact, h.bank_count, h.output), (1, 42157, 1258, "100"))
        self.assertEqual((g.balance, g.contact, g.bank_count, g.output), (-3, 42293, 1262, "100"))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_distinct_prefixes_same_final_bit(self):
        n = 24
        for c in range(2):
            h = replay(1, 0, c, "H"*(n-1)+"0", "1"*n)
            self.assertEqual(h.balance, n*(1-2*c))
            self.assertEqual(h.cells[-1][2], 0)
            self.assertEqual(h.bank_count, 155+276*n-h.balance)


if __name__ == "__main__":
    unittest.main()
