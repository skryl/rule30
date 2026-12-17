from itertools import product
import unittest

from research.general.pulses.pulse_chain import Stage, binary, layout, replay


class TestPulseChain(unittest.TestCase):
    def test_raw(self):
        for a, b, c, d, e in product((0, 1), repeat=5):
            stages = [Stage(a, (b,)), Stage(c, (d,))]
            row, sites = layout(stages, e)
            self.assertEqual(sites, [0, 4, 68])
            self.assertEqual(row, a + (b << 1) + (c << 4) + (d << 5) + (e << 68))
            mid = c ^ (e and not d)
            final = a ^ (mid and not b)
            self.assertEqual(list(replay(stages, e)), [(0, 68, e), (32, 36, mid), (34, 34, final)])

    def test_programs(self):
        for g, h, x, y, b in product(range(16), range(16), range(2), range(2), range(2)):
            stages = [binary(g, x), binary(h, y)]
            mid = h >> (2*y + b) & 1
            result = g >> (2*x + mid) & 1
            self.assertEqual(list(replay(stages, b))[-1][-1], result)

    def test_limit(self):
        # The cap protects this demonstration from the power tower in the proof.
        with self.assertRaises(ValueError):
            layout([Stage(0, (0,))] * 3, 0)
