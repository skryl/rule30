"""Independent cyclic-tag and rank checks, plus local physical interventions."""
import unittest
from itertools import product

from research.track.spool.depth import clock_index, gates, inverse, layout, rank, spill, trial
from research.track.spool.track_spool import epoch


class Depth(unittest.TestCase):
    def test_programs(self):
        for d in range(4):
            for n in range(5):
                for data in product("01", repeat=n):
                    bits = "".join(data)
                    rows = list(trial(bits, d))
                    self.assertEqual(len(rows), 2*d+4)
                    self.assertEqual(epoch(*rows[-1][2:]), spill(bits, d))

    def test_rails(self):
        for n in range(1, 33):
            for y in (False, True):
                sites = [(rail, i) for _, marks in layout(n, 2*n, y)
                         for rail, i, _ in marks]
                self.assertEqual(len(set(sites)), len(sites))
                self.assertTrue(all(0 <= i <= clock_index(n, y) for _, i in sites))
                if y:
                    self.assertTrue(all(i > clock_index(n, False) for _, i in sites))
            self.assertEqual(rank(n, False, n-1, 1), clock_index(n, False))
            self.assertEqual(rank(n, True, n-1, 4), clock_index(n, True))
            for i in range(n):
                for r in range(4):
                    receiving = rank(2*n, False, 2*i+r//2, r%2)
                    emitted = rank(n, True, i, r+1)
                    self.assertEqual(receiving, emitted + int(i == n-1 and r == 3))
                self.assertEqual(inverse(2*n, False, i), inverse(n, True, 2*i+1))

    def test_gate(self):
        for bits in product("01", repeat=7):
            self.assertEqual(list(gates(bits)), [(int(b), 1-int(b)) for b in bits])


if __name__ == "__main__":
    unittest.main()
