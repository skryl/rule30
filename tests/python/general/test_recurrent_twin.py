import itertools
import unittest

from research.general.recurrent.recurrent import LEFT
from research.general.twin_nand.recurrent_twin import COMMANDS, replay, seed


class TwinTest(unittest.TestCase):
    def expected(self, program, bits, masks, visits):
        a, b = map(int, bits)
        g = 1 ^ a*b
        for i, visit in enumerate(visits):
            c, z = map(int, program[i] if i < len(program) else "10")
            e, h, r = map(int, masks[i] if i < len(masks) else "000")
            x, y = c, g
            if i % 2 == 0:
                x, y = x ^ e, y ^ h
            self.assertEqual(visit.first, f"{x}{y}{z}")
            x = int(x == y)
            if i % 2:
                x, y = x ^ e, y ^ h
            self.assertEqual(visit.second, f"{x}{y}{z}")
            self.assertEqual(visit.control, c)
            g = z ^ 1 ^ (x & y) ^ r
            self.assertEqual(visit.output, g)
            self.assertEqual(visit.lamp, g)
            self.assertEqual(visit.tick - visit.target_site,
                             visit.output_tick - visit.output_site)

    def test_all_128_cases(self):
        cases = set()
        for word in COMMANDS:
            c, z = map(int, word)
            program = (word, word)
            for g, late, k in itertools.product((0, 1), (0, 1), range(8)):
                # A first update chooses the incoming value for the later test.
                masks = ([f"00{g ^ 1 ^ z}"] if late else []) + [f"{k:03b}"]
                bits = "11" if late or not g else "10"
                visits = list(replay(seed(program, *map(int, bits)), 3, masks))
                self.expected(program, bits, masks, visits)
                cases.add((c, z, g, late, k))
        self.assertEqual(len(cases), 128)

    def test_quiet(self):
        program = ("01", "11", "10", "00")
        row = seed(program, 0, 1)
        visits = list(replay(row, 12))
        self.expected(program, "01", (), visits)
        self.assertEqual(len(visits), 12)
        other = seed(program, 1, 0)
        self.assertEqual(row.left, LEFT)
        self.assertEqual(row.right, "0")
        self.assertEqual(row.start, other.start)
        self.assertEqual([j for j in range(row.start, 256) if row[j] != other[j]], [21, 32])

    def test_permanent(self):
        row = seed((), 1, 1)
        clean = list(replay(row, 10))
        marked = list(replay(row, 10, ("000", "001")))
        self.assertEqual(clean[0], marked[0])
        for plain, changed in zip(clean[2:], marked[2:]):
            self.assertNotEqual(plain.first[1], changed.first[1])
            self.assertNotEqual(plain.output, changed.output)

    def test_validation(self):
        with self.assertRaises(ValueError):
            seed(("010",), 0, 0)
        with self.assertRaises(ValueError):
            seed((), 2, 1)
        with self.assertRaises(ValueError):
            list(replay(seed((), 0, 1), 1, ("00",)))
