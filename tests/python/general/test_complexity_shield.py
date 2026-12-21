from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity import shield
from research.general.complexity.three import PRELOAD
from research.general.orbits.orbits import EXE


class ShieldTest(TestCase):
    def test_cost(self):
        for d, m, scale in [(38, 1, 683), (48, 55, 17145), (2521, 1897, 600001)]:
            j = 0
            for t in range(61):
                self.assertEqual(shield.age(t, d, m), j)
                self.assertEqual(9*j+scale, scale*10**t)
                j = 10*(d+j) + 303*m

    def test_clock_edge(self):
        # One more trit of R is restored regardless of the next input.
        history = shield.aligned.Q[::-1]
        for r, q in product(range(12), "012"):
            out, _ = shield.aligned.unscan((history[:r]+q)[::-1], shield.flow.TILES[0])
            self.assertEqual(out[::-1], history[:r+1])

    @skipUnless(PRELOAD.is_file() and EXE.is_file(), "build preload_fast and orbit_fast")
    def test_controlled_reload(self):
        start = shield.seed([0, 0])
        self.assertEqual((len(start.data), start.start), (139507, -139506))
        self.assertEqual(12*shield.age(2, 38, 1) + 13, 90169)
        for x, y in product(range(2), repeat=2):
            row = shield.seed([x, y])
            self.assertEqual(int(row.data, 2)-int(start.data, 2), (x << 8061) + (y << 135173))
            self.assertEqual((row[-8061], row[-135173]), (x, y))
            _, states, bit = shield.read(row, 2)
            self.assertEqual(states, [(0, 1), (x, 1-x)])
            self.assertEqual(bit, int(x or not y))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            shield.age(-1, 1, 1)
        with self.assertRaises(ValueError):
            shield.seed([1, 0, 2])
        with self.assertRaises(ValueError):
            shield.read(shield.seed([1]), 2)
