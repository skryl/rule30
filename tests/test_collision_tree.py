import itertools
import os
import unittest

from research.collision.tree.collision_tree import BRANCH, EQUAL, halted, layout, leaves, parse, plan, replay
from research.general.weighted.weighted import reference


class TreeTest(unittest.TestCase):
    def test_all_two_label_tables(self):
        instructions = [("halt",)]
        for c in ("x", "y"):
            instructions.extend(("i"+c, i) for i in range(2))
            instructions.extend(("d"+c, a, b) for a, b in itertools.product(range(2), repeat=2))
        for table in itertools.product(instructions, repeat=2):
            for pc, k in itertools.product(range(2), range(4)):
                cases = list(plan(table, k, pc))
                self.assertLessEqual(len(cases), (k+1)**2)
                for x, y in itertools.product(range(4), repeat=2):
                    expected = int(not halted(table, k, pc, x, y))
                    direct = leaves(table, k, pc, x, y, unpruned=True)
                    compact = [region.bind(x, y) for region in cases]
                    for terms in (direct, compact):
                        self.assertEqual(sum("0" not in t.factors for t in terms), expected)

    def test_real_commands(self):
        for table in (parse(BRANCH), parse(EQUAL), parse("iy 1,dx 2 1,dy 3 0,halt")):
            for x, y, k in itertools.product(range(3), range(3), range(6)):
                expected = int(not halted(table, k, 0, x, y))
                for tree in (False, True):
                    terms = leaves(table, k, 0, x, y, unpruned=tree)
                    text = "".join(t.commands() for t in terms)
                    self.assertEqual(reference(text), (1, 5*expected))
                    self.assertEqual(layout(terms).packets, len(text))

    def test_quadratic(self):
        table = parse("dx 0 1,dy 1 2,halt")
        for k in (0, 1, 5, 12, 64):
            a = leaves(table, k, 0, 0, 0)
            b = leaves(table, k, 0, 10**100, 10**100)
            sizes = layout(a)
            self.assertEqual(sizes, layout(b))
            self.assertLessEqual(sizes.packets, 37*(k+1)**2)
            self.assertLessEqual(sizes.deadline, 192+46361*(k+1)**2)
            self.assertLessEqual(sizes.width, 907+213490*(k+1)**2)

    def test_invalid(self):
        for text in ("", "ix 1", "dy 0", "dy -1 0", "stop"):
            with self.assertRaises(ValueError):
                parse(text)
        with self.assertRaises(ValueError):
            leaves(parse(BRANCH), -1, 0, 1, 2)

    @unittest.skipUnless(os.getenv("COLLISION_TREE_FULL"), "native raw trajectories")
    def test_raw(self):
        for tree in (False, True):
            for x, y in itertools.product(range(2), repeat=2):
                r = replay(parse(BRANCH), 2, 0, x, y, unpruned=tree)
                self.assertEqual(r.layout.packets, 76 if tree else 111)
                self.assertEqual(r.alarm, r.layout.deadline if x and not y else None)
        for table in ("halt", "ix 0"):
            r = replay(parse(table), 0, 0, 0, 0)
            self.assertEqual(r.alarm is not None, table == "halt")


if __name__ == "__main__":
    unittest.main()
