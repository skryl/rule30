"""Fixed two-rail cells, the sharp cold boundary and the exact program."""
import unittest
from itertools import product

from research.track.spool.edge import depth, fixed, inspect, records, replay
from research.track.spool.second import source
from research.track.spool.track_spool import epoch


class Edge(unittest.TestCase):
    def test_cells(self):
        for n in range(1, 18):
            v = "1"*n
            d = depth(n)
            bits = fixed(v, 4, d)
            self.assertEqual(bits.count("0"), 4**d+1)
            for j in range(n):
                other = fixed(v[:j]+"0"+v[j+1:], 4, d)
                self.assertEqual(len(bits), len(other))
                self.assertEqual([i for i, pair in enumerate(zip(bits, other)) if pair[0] != pair[1]],
                                 [28+21*j, 38+21*j])

    def test_rails(self):
        v = "100110"
        bits = fixed(v, 0)
        self.assertEqual(list(inspect(bits, v, literal=True)), list(inspect(bits, v)))

    def test_all_small(self):
        for n in range(4):
            for data in product("01", repeat=n):
                v = "".join(data)
                for p in (0, 4):
                    bits = fixed(v, p)
                    self.assertEqual(len(list(inspect(bits, v))), n+1)
                    t, _, final = list(replay(v, p))[-1]
                    self.assertEqual(t, 3*depth(n)+8)
                    self.assertEqual(final, (records("0"+v), p))

    def test_larger(self):
        for p in (0, 4):
            v = "10101"
            self.assertEqual(list(replay(v, p))[-1][2], (records("0"+v), p))

    def test_variable_code_sharpness(self):
        for d in range(1, 4):
            bits = "0"+"1"*31+"01000"+"1"+"0"*(4**d-4)
            self.assertEqual(bits.count("0"), 4**d+1)
            state = source(bits, d)
            for _ in range(2*(3*d+8)):
                state = epoch(*state)
            self.assertEqual(state, (records("01"), 4))


if __name__ == "__main__":
    unittest.main()
