import itertools
import random
import unittest

from research.general.clock_tiles import clock_tiles as tiles
from research.general.clock_tiles import nand_link
from research.general.rule30.rule30 import Row


class Tiles(unittest.TestCase):
    def test_taps(self):
        trace = tiles.check()
        self.assertEqual(len(trace), 18)
        self.assertEqual(trace[6][82:85], "718")
        self.assertEqual(trace[7][82], "e")
        for x, y in itertools.product(range(2), repeat=2):
            word = "".join(map(str, tiles.seed(x, y)))
            self.assertEqual(len(word), 232)
            evolved = list(Row(word, right=word).cone(6, 237, 6))[-1]
            for f, site in enumerate(tiles.TAPS):
                self.assertEqual(evolved[site], f >> (2*x+y) & 1)

    def test_nand_cascade(self):
        rng = random.Random(17)
        for x, y, c in itertools.product(range(2), repeat=3):
            data = tiles.patch(x, y, c)
            self.assertEqual(data ^ tiles.patch(x ^ 1, y, c), 1 << 93)
            self.assertEqual(data ^ tiles.patch(x, y, c ^ 1), 3)
            for tail in (0, (1 << 70)-1, rng.getrandbits(70)):
                first, second = tiles.cascade(x, y, c, tail)
                word = f"{data:0137b}"[::-1] + f"{tail:070b}"[::-1]
                rows = list(Row(word).cone(101, 104, 101))
                self.assertEqual((first, second), (rows[85][3], rows[101][0]))

    def test_delayed_link(self):
        for x, y, c in itertools.product(range(2), repeat=3):
            z = 1 - (x & y)
            for n in (0, 1, 3, 7):
                seed = nand_link.encode(x, y, c, n)
                self.assertEqual(len(seed), 197 + 272*n)
                self.assertEqual(seed[3], c)
                for right in (None, 835):
                    samples, final = nand_link.replay(x, y, c, n, right)
                    self.assertEqual(samples, [(136+221*k, 151+272*n-51*k, z)
                                               for k in range(n+1)])
                    end = 150 + 221*n
                    self.assertEqual(final, (end, end, 1 - (z & c)))

    def test_scalar_link(self):
        seed = nand_link.encode(1, 1, 1, 1)
        row = Row("".join(map(str, seed)), left="1101", right="11011")
        samples = list(row.cone(371, 423, 371))
        self.assertEqual(samples[136][423-371], 0)
        self.assertEqual(samples[357][372-371], 0)
        self.assertEqual(samples[-1][0], 1)


if __name__ == "__main__":
    unittest.main()
