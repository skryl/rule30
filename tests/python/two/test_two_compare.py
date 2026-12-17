from itertools import product
from unittest import TestCase

from research.general.orbits.orbits import cone
from research.two.compare.two_compare import BASE, Config, encode, evolve, follow, replay


class Compare(TestCase):
    def test_all_ticks(self):
        for x, y in product(range(4), repeat=2):
            m = (0, BASE, 0xfffe, 0xffff)[(x+2*y) % 4]
            t = 7+2048*min(x, y)
            steps = replay(x, y, t+2048, m)
            self.assertEqual(steps[2*min(x, y)][1], Config("x", x-min(x, y), y-min(x, y)))
            self.assertEqual(steps[2*min(x, y)+2][0], t)
            if x == y:
                self.assertEqual(steps[-1][:2], (t, Config("stop", 0, 0)))
            elif x < y:
                self.assertEqual(steps[-1][:2], (t+2048, Config("growX", 1, y-x-1)))
            else:
                self.assertEqual(steps[-1][:2], (t+2048, Config("growY", x-y-1, 1)))

    def test_whole_successors(self):
        # Cover each branch including both ways to reach the Y instruction.
        for state in [Config("x", 0, 0), Config("x", 2, 1), Config("y", 0, 0),
                      Config("y", 1, 1), Config("check", 0, 0), Config("check", 0, 1),
                      Config("growX", 1, 1), Config("growY", 1, 0)]:
            src = encode(state)
            pc, cost = follow(state.pc, src[0])
            self.assertEqual(pc, state.step().pc)
            dst = encode(state.step())
            actual = evolve(src, cost)
            self.assertEqual(len(actual.left), len(dst.left))
            lo = min(actual.start, dst.start)-len(dst.left)
            hi = max(actual.start+len(actual.data), dst.start+len(dst.data))+1
            self.assertEqual(cone(actual, lo, hi), cone(dst, lo, hi))

    def test_reference(self):
        for pair in [(0, 0), (0, 1), (1, 0)]:
            self.assertEqual(replay(*pair, 70), replay(*pair, 70, backend="python"))

    def test_illegal(self):
        for args in [("check", 1, 1), ("stop", 0, 1), ("x", 1, -1), ("bad", 0, 0)]:
            with self.assertRaises(ValueError):
                Config(*args)
