"""Independent cone checks and whole detector runs of the generated address."""
from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.follow.hidden_tile_follow_computed import LINE, install, record, replay


class ComputedAddress(unittest.TestCase):
    def test_switches(self):
        zero = record(0, 0, 0, 0, 0)
        for k, offsets in enumerate((
            [107],
            [96, 97, 99, 100, 101, 103, 104, 106, 108],
            [92],
            [18, 19, 21, 22, 23, 25, 26, 28, 30],
            [39, 42, 44, 45, 46],
        )):
            variant = record(*(i == k for i in range(5)))
            self.assertEqual([i for i, pair in enumerate(zip(zero, variant)) if pair[0] != pair[1]],
                             offsets)

    def test_cones(self):
        for q, x, y, b, c in product(range(2), repeat=5):
            z = Row(record(q, x, y, b, c), 0, "01010", "10")
            cells = list(z.cone(0, 125, 91))
            self.assertEqual((cells[0][107], cells[3][111], cells[0][92]), (q, x, y))
            self.assertEqual((cells[39][105], cells[50][101]), (q & x & y,) * 2)
            self.assertEqual((cells[54][84], cells[41][87]), (b, c))
            self.assertEqual(cells[91][91], q & (c if x & y else b))
            self.assertEqual("".join(str(cells[t][t] + 2 * cells[t][t+1]) for t in range(91)),
                             LINE)
            if not q:
                self.assertEqual(cells[17][17:126], cells[0][:109])

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_ordinary(self):
        for q, x, y, b, c in product(range(2), repeat=5):
            z = replay(q, x, y, b, c)
            self.assertEqual((z.address, z.copy, z.entries), (q & x & y, q & x & y, (b, c)))
            answer = q & (c if x & y else b)
            self.assertEqual((z.output, z.reports), (answer, (12411,) * answer))

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_interventions(self):
        for x, y, b, c in product(range(2), repeat=4):
            a = x & y
            for flip, answer in (("address", b if a else c), ("copy", b if a else c),
                                 ("first", c if a else 1 - b), ("second", 1 - c if a else b)):
                z = replay(1, x, y, b, c, n=181, flip=flip)
                self.assertEqual(z.copy, a ^ (flip == "address"))
                self.assertEqual((z.output, z.reports), (answer, (12479,) * answer))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            record(1, 1, 0, 0, 2)
        with self.assertRaises(ValueError):
            install(1, 1, 0, 0, 1, n=179)


if __name__ == "__main__":
    unittest.main()
