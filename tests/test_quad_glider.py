"""Raw Rule 30 replays for the two-input glider and independent records."""

import itertools
import random
import unittest

from research.general.orbits.orbits import cone, sample
from research.quad.glider import quad_glider as g
from research.general.rule30.rule30 import Row


class GliderTests(unittest.TestCase):
    def test_inputs_and_tails(self):
        self.assertEqual(g.FIRST & g.LAST, 0)
        for a, b in itertools.product((0, 1), repeat=2):
            x = g.initial('1101', a, b, '101')
            y = g.initial('', a, b)
            self.assertEqual((x[19], x[270]), (a, b))
            self.assertEqual(len(x.left), 12029)
            self.assertEqual(len(x.right), 372)
            self.assertEqual(cone(x, -40000, -4*g.WIDTH), cone(y, -40000, -4*g.WIDTH))
            self.assertEqual(cone(x, 510+372*3, 10000), cone(y, 510+372*3, 10000))

    def test_ordinary(self):
        for a, b, d in itertools.product((0, 1), (0, 1), ('0', '1', '01110100', '10'*12)):
            _, reports = g.replay(d, a, b, len(d)+3, '1011110')
            self.assertEqual(reports, (d if a & b else '0'*len(d)) + '000')

    def test_inactive(self):
        for a, b in [(0, 0), (0, 1), (1, 0)]:
            x = g.initial('01010', a, b, '1101')
            times = [46, 92, 460, 1840]
            expected = cone(x, -4800, 2800)
            actual = sample(x, [(t, t-4800, 7600) for t in times])[1]
            self.assertEqual(actual, [expected]*len(times))

    def test_marker_with_arbitrary_continuation(self):
        rng = random.Random(1013)
        for bit in (0, 1):
            tile = g.tile(bit, 0)
            for _ in range(5):
                memory = g.word(rng.getrandbits(128), 128)
                upper = g.word(rng.getrandbits(600), 600)
                x = Row(tile+'0010'+upper, left=memory)
                y = Row(tile, left=memory, right=g.hidden.WORDS[0])
                windows = [(t, t-32, 34) for t in range(390)]
                self.assertEqual(sample(x, windows)[1], sample(y, windows)[1])
                self.assertEqual(sample(x, [(390, 390, 4)])[1], ['0010'])

    def test_copy_dependency(self):
        # A separate intervention test. The ordinary replays above never flip cells.
        for a, b, d in itertools.product((0, 1), repeat=3):
            x = g.initial(str(d), a, b)
            expected = d ^ (a & b)
            windows = [(392, 136, 1), (393, 135, 1)]
            self.assertEqual(sample(x, windows)[1], [str(expected)]*2)
            self.assertEqual(sample(x, windows, flip=(392, 136))[1],
                             [str(expected), str(1-expected)])


if __name__ == '__main__':
    unittest.main()
