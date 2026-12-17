import unittest
from itertools import product

from research.hidden_tile.watch.hidden_tile_watch import DETECTOR, GROW, PROGRAM, install, replay, source, word


class HiddenWatchTests(unittest.TestCase):
    def test_data_locations(self):
        n = 5
        m = n + 2
        plain = install(word(n, 0, 0, 0))
        self.assertEqual(len(DETECTOR), 34)
        self.assertEqual((len(plain.data), plain.start), (282 * m + 184, -272 * m - 136))
        for a, b, c in product(range(2), repeat=3):
            row = install(word(n, a, b, c))
            self.assertEqual((row.start, row.left, row.right), (plain.start, plain.left, plain.right))
            sites = [row.start + i for i, z in enumerate(row.data) if z != plain.data[i]]
            self.assertEqual(sites, c * [-68 * m - 6, -68 * m - 5] +
                             b * [-68 * m + 20, -68 * m + 21] +
                             a * [10 * m + 20, 10 * m + 21])

    def test_second_generation(self):
        for n in (0, 3, 9):
            for c in range(2):
                tape = word(n, 0, 1, c)
                k = 16 * n + 3
                states = list(PROGRAM.states(tape, k + 4))
                self.assertEqual(states[k], (3, "100" + "0" * c))
                self.assertEqual(states[k + 1], (4, "00" + "0" * c + "1"))
                self.assertEqual(states[k + 3 + c], (6 + c, "1"))
            silent = source(word(n, 0, 1, 1), turns=55)
            self.assertEqual((silent.size, silent.marks), (57 * len(GROW), ()))

    def test_every_tick(self):
        for n in (0, 2):
            for a, b, c in product(range(2), repeat=3):
                _, data = replay(n, a, b, c, scalar=True)
                self.assertEqual(bool(data.hits), data.labels == "010")
                self.assertFalse(data.sum_cleared)
                self.assertEqual(bool(data.command_raised), not c)

    def test_longer_pass(self):
        _, yes = replay(20, 0, 1, 0, backend="python")
        self.assertEqual((yes.source.marks, yes.hits), ((326,), (1528,)))
        _, no = replay(20, 0, 1, 1, backend="python")
        self.assertFalse(no.hits)

    def test_domain(self):
        for w in ("", "0", "1111", "0000x100111", "00000000111"):
            with self.assertRaises(ValueError):
                install(w)
        with self.assertRaises(ValueError):
            word(-1, 0, 1, 0)
        with self.assertRaises(ValueError):
            replay(0, 0, 1, 0, extra=-1)
