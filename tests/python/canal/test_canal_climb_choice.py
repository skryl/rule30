from itertools import product
import unittest

from research.canal.climb.canal_climb import mount
from research.canal.climb_choice.canal_climb_choice import blocks, install, pin, plan, replay, stock


class TestClimbChoice(unittest.TestCase):
    def test_preparations(self):
        for n in (0, 1, 7, 15, 29):
            self.assertEqual(stock(n), int(mount(n, 0).data[::-1], 2))

    def test_disjoint_blocks(self):
        m, indices = plan(3)
        self.assertEqual((m, indices), (45, (1, 5, 29)))
        base = install(m, indices, "000")
        for j, (start, width, low, high) in enumerate(blocks(m, indices)):
            other = install(m, indices, "0"*j+"1"+"0"*(2-j))
            self.assertNotEqual(low, high)
            self.assertEqual(base.data[:start], other.data[:start])
            self.assertEqual(base.data[start+width:], other.data[start+width:])
            self.assertEqual(start+width, pin(indices[j]))

    def test_all_assignments(self):
        m, indices = plan(3)
        for opts in product("01", repeat=3):
            word = "".join(opts)
            target = {0: 753, 1: 2365, 2: 12037, -1: None}[word.find("1")]
            self.assertEqual(replay(m, indices, word)[2], target)

    def test_short_python_cones(self):
        m, indices = plan(2, 0)
        for flags in ("00", "01", "10", "11"):
            self.assertEqual(replay(m, indices, flags, "python")[1:],
                             replay(m, indices, flags)[1:])

    def test_invalid(self):
        self.assertEqual(plan(0), (1, ()))
        for choices in [(2, 2), (4,), (1, 2)]:
            with self.assertRaises(ValueError):
                list(blocks(4, choices))
