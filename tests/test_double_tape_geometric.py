import unittest
from itertools import product

from research.double_tape.geometric import double_tape_geometric as g
from research.general.orbits.orbits import sample


class Geometric(unittest.TestCase):
    def test_arithmetic(self):
        for b, up in product(range(4), range(2)):
            hit, = g.replay(0, 0, b, up, backend="python")
            self.assertEqual((hit.old, hit.hit, hit.new), (b, 1, (b+(1 if up else -1)) % 4))
            wait, = g.replay(0, 1, b, up, through=0, backend="python")
            self.assertEqual((wait.old, wait.hit, wait.new), (b, 0, b))

    def test_full_transition(self):
        start, stop = g.replay(0, 1, 3, 1)
        self.assertEqual(start, g.Observation(0, 0, 1, 0, 3, 0, 3))
        self.assertEqual(stop, g.Observation(129280, 1, 0, 1, 3, 1, 0))

    def test_shorter_endpoint(self):
        stop, = g.replay(1, 2, 0, 0, spacing=2, shorten=0, backend="python")
        self.assertEqual(stop, g.Observation(0, 1, 0, 1, 0, 1, 3))
        initial = g.geometric(1, 2, 0, 0, spacing=2)
        o = g.offset(2)
        checks = [(24, o+24+184, 2), (5909, o+5909+184, 17),
                  (5911, o+5911+200, 1), (5922, o+5922+184, 2)]
        normal = sample(initial, checks, "python")[1]
        early = sample(initial, checks, "python", flip=(0, o+g.ENDPOINT))[1]
        self.assertEqual(normal[:2], early[:2])
        self.assertEqual(normal[2:], ["0", "00"])
        self.assertEqual(early[2:], ["1", "11"])

    def test_left_independent(self):
        row0, row1 = (g.geometric(a, 0, 2, 0, spacing=2) for a in (0, 2))
        self.assertEqual([i for i, (x, y) in enumerate(zip(row0.data, row1.data)) if x != y],
                         [200, 200+2*g.LEFT_UNIT])
        self.assertEqual((row0.left, row0.right), (row1.left, row1.right))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            g.geometric(3, 1, 2, 1, spacing=1)
        with self.assertRaises(ValueError):
            g.geometric(0, 0, 4, 0)
        with self.assertRaises(ValueError):
            g.replay(0, 1, 0, 0, shorten=1)


if __name__ == "__main__":
    unittest.main()
