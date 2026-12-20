"""Check the normalization lemma independently of the physical width bound."""

import unittest

from research.general.block_codes.width import replay, shortest, tiling
from research.general.orbits.orbits import EXE


def any_grid(data, m):
    """Enumerate every phase, with no normalization."""
    for shift in range(m):
        row = "0"*shift + data
        words = {row[k:k+m].ljust(m, "0") for k in range(0, len(row), m)}
        if len(words - {"0"*m}) == 1:
            return True
    return False


class Width(unittest.TestCase):
    def test_every_grid(self):
        for n in range(1, 1024):
            data = f"{n:010b}"
            for m in range(2, 12):
                self.assertEqual(tiling(data, m) is not None, any_grid(data, m))
            tile, logical = shortest(data)
            rebuilt = "".join(tile if k == "1" else "0"*len(tile) for k in logical)
            self.assertEqual(rebuilt.strip("0"), data.strip("0"))

    def test_normalizes_and_pads(self):
        self.assertEqual(tiling("00110000110", 3), ("110", "101"))
        self.assertEqual(shortest("1"), ("10", "1"))
        self.assertIsNone(tiling("1101111001101001011111001111111", 29))
        for row, m in (("", 2), ("000", 3), ("1", 1), ("1?", 2)):
            with self.assertRaises(ValueError):
                tiling(row, m)

    def test_one_seed(self):
        through = 256 if EXE.is_file() else 36
        engine, data = replay("1", range(through+1))
        if EXE.is_file():
            self.assertNotEqual(engine, "python")
        for t, row, tile, logical in data:
            self.assertEqual(len(row), 2*t+1)
            self.assertEqual(tile, row.ljust(2, "0"))
            self.assertEqual(logical, "1")

    def test_finite_seeds(self):
        for seed in ("1111", "110001010111", "100000010000001", "1010101"):
            ticks = [(len(seed) + 30)//2+1, len(seed)+32]
            engine, data = replay(seed, ticks)
            self.assertEqual(data, replay(seed, ticks, "python")[1])
            for t, row, tile, logical in data:
                self.assertEqual(len(row), len(seed)+2*t)
                self.assertEqual((tile, logical), (row, "1"))


if __name__ == "__main__":
    unittest.main()
