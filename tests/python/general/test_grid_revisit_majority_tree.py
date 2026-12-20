import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_majority_tree as t
from research.general.orbits.orbits import EXE


class TreeTest(unittest.TestCase):
    def test_compiler(self):
        for shape in ((), (0,), (1,), (1, 1), (0, 2)):
            tree = t.plan(shape)
            row = tree.install("0"*tree.inputs)
            self.assertEqual((row.left, row.right), ("0", "0"))
            self.assertEqual(len(row.data), 73+246*len(tree.program))
            self.assertLess(len(tree.program), 27*len(tree.schedule)**4)
            self.assertLessEqual(tree.schedule[-1].tick+340, 246*len(tree.program))
            occupied = set()
            for j in range(tree.inputs):
                pins = tree.pins(j)
                self.assertIn(len(pins), (1, 2))
                self.assertFalse(occupied.intersection(pins))
                occupied.update(pins)
                loaded = tree.install("0"*j+"1"+"0"*(tree.inputs-j-1))
                diffs = {row.start+i for i, (a, b) in enumerate(zip(row.data, loaded.data))
                         if a != b}
                self.assertEqual(diffs, set(pins))
            self.assertEqual(len(occupied), 4*len(tree.schedule)-2)
        with self.assertRaises(ValueError):
            t.plan((1, -1))
        with self.assertRaises(ValueError):
            t.plan((3,)).install("00")

    def check(self, shape, data, backend="auto"):
        tree = t.plan(shape)
        row = tree.install(data)
        engine, actual = tree.observe(row, backend=backend)
        path, a, b = t.reference(shape, data)
        self.assertEqual(actual.record.path, path)
        self.assertEqual(actual, t.Access(actual.record, a, a | b, a | b))
        runner, trial = tree.observe(row, backend=backend, flip_at=actual.record)
        self.assertEqual(engine, runner)
        self.assertEqual(trial, t.Access(actual.record, a, (1-a) | b, (1-a) | b))
        return actual

    def test_empty(self):
        self.check((), "10", "python")
        self.check((0, 0, 0), "01", "python")

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_two_levels(self):
        for root, l, r in product("01", repeat=3):
            value = self.check((1, 1), root+l+"0010"+r+"0110")
            self.assertEqual(value.record.path, (int(root), int(l if root == "0" else r)))
        self.assertEqual(self.check((1, 1), "10001011000"),
                         t.Access(t.Sample((1, 1), 84477), 0, 0, 0))

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_three_way(self):
        actual = self.check((2, 1), "11"+"00000"+"11111"+"10110")
        self.assertEqual(actual.record.path, (2, 1))
        self.assertEqual(actual.selected, 1)


if __name__ == "__main__":
    unittest.main()
