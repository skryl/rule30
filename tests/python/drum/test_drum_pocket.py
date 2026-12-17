import unittest
from itertools import product

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.drum.pocket.drum_pocket import install, replay, schedule


class DrumPocketTest(unittest.TestCase):
    def test_inputs(self):
        p = "SHHE"
        r = install(p, 0, 0, full=True)
        for a, b in product(range(2), repeat=2):
            z = install(p, a, b, full=True)
            self.assertEqual([i for i in range(z.start, 12) if z[i] != r[i]], [1]*b+[5]*a)
            self.assertEqual([z[i] for i in range(12, 120)], [0]*108)
            for i in range(z.start-300, z.start):
                self.assertEqual(z[i], bit(252+i))

    def test_quiet_affine(self):
        u, lag, n = 4, 7, 30
        v = 3*u+lag
        w = 3*(u+1)+lag
        f = schedule(u, v, w, n)
        for a, b, x, y in product(range(2), repeat=4):
            changes = [j for j, flag in ((u, x), (u+1, y)) if flag]
            _, pins, state = replay(f, a, b, edits=changes)
            expected = {u: a, u+1: b, v: a ^ x, w: b ^ y}
            self.assertEqual(pins, "".join(str(expected.get(i, 0)) for i in range(n)))
            self.assertEqual(state, (a ^ x, b ^ y))

    def test_silent_swap(self):
        for a, b in product(range(2), repeat=2):
            result = replay("HSEHE", a, b, full=True)
            self.assertEqual(result[1:], (f"00{b}0{a}", (b, a)))
            self.assertEqual(replay("HSEHE", a, b, "python")[1:], result[1:])

    def test_bounds(self):
        with self.assertRaises(ValueError):
            replay("HSE", 1, 1, edits=[0])
        with self.assertRaises(ValueError):
            schedule(1, 2, 4, 8)
        with self.assertRaises(ValueError):
            install("X", 0, 0)
