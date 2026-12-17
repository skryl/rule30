import unittest
from itertools import product

from research.double_tape.gapped import double_tape_gapped as g
from research.general.orbits.orbits import sample


class Gapped(unittest.TestCase):
    def test_all_local_cones(self):
        for b, up, hit, tail in product(range(8), range(2), range(2), range(32)):
            self.assertEqual(g.local(b, up, hit, tail),
                             (b, hit, (b+hit*(1 if up else -1)) % 8))

    def test_program_returns(self):
        for b, up in product(range(8), range(2)):
            self.assertEqual(g.unmarked(b, up), g.code(b, up) | (1 << 20))

    def test_zero(self):
        for b, up in product(range(8), range(2)):
            zero, = g.replay(0, 0, b, up, backend="python")
            self.assertEqual(zero, g.Observation(0, 0, 0, 0, b, 1, (b+(1 if up else -1)) % 8))

    def test_one_cell(self):
        row = g.machine(1, 1, 0, 0)
        o = g.offset(1)
        checks = [(0, o+180, 20), (1, o+201, 1), (11, o+191, 7)]
        normal = sample(row, checks, "python")[1]
        early = sample(row, checks, "python", flip=(0, o+g.ENDPOINT))[1]
        self.assertEqual(normal[0], early[0])
        self.assertEqual((normal[1], g.read(g.packed(normal[2]))), ("0", 0))
        self.assertEqual((early[1], g.read(g.packed(early[2]))), ("1", 7))
        now, = g.replay(1, 1, 0, 0, shorten=0, backend="python")
        self.assertEqual(now, g.Observation(0, 1, 0, 1, 0, 1, 7))

    def test_positive(self):
        wait, = g.replay(0, 1, 7, 1, through=0, backend="python")
        self.assertEqual(wait, g.Observation(0, 0, 1, 0, 7, 0, 7))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            g.machine(3, 1, 7, 0, spacing=2)
        with self.assertRaises(ValueError):
            g.machine(0, 0, 8, 1)
        with self.assertRaises(ValueError):
            g.replay(0, 0, 0, 0, through=1)
        with self.assertRaises(ValueError):
            g.local(1, 1, 1, 32)


if __name__ == "__main__":
    unittest.main()
