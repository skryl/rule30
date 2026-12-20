"""Read exactly one preassigned Rule 30 cell per depth-three evaluation."""
from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_deep as deep


class TestDeep(TestCase):
    def check(self, f, a):
        keys = [k for g in f for c in g for k, _ in c]
        l, c, g = len(keys), sum(map(len, f)), len(f)
        for outer in (False, True):
            layout = deep.compile_circuit(outer, f)
            x = layout.install(a)
            self.assertEqual(x, deep.seed(outer, f, a))
            self.assertEqual(-x.start, 69 + 192*l + 72*c + 120*g)
            self.assertEqual(len(x.data), 129 + 290*l + 104*c + 186*g)
            self.assertEqual([k for _, k in layout.inputs], keys)
            sites = [z for z, _ in layout.inputs]
            self.assertEqual(sites, sorted(set(sites), reverse=True))
            changed = {i + x.start for i, b in enumerate(x.data) if b != layout.blank.data[i]}
            self.assertEqual(changed, {z for z, k in layout.inputs if a[k]})
            _, result = deep.observe(layout, a)
            self.assertEqual(result, deep.eval_circuit(outer, f, a))

    def test_empty_levels(self):
        for f in [[], [[]], [[[]]], [[], [[]]], [[[("x", False)]], [[], []]]]:
            self.check(f, {"x": True})

    def test_all_assignments(self):
        f = [[[("x", False), ("y", True)], [("x", True), ("z", False)]],
             [[("x", True)], [("x", False), ("z", False)]],
             [[("z", True), ("y", False)], [("y", True), ("x", True)]]]
        for a in product([False, True], repeat=3):
            self.check(f, dict(zip("xyz", a)))

    def test_arbitrary_fanins(self):
        rng = Random(30)
        a = {i: bool(rng.randrange(2)) for i in range(7)}
        for shape in [[[16]], [[1] * 16], [[1]] * 16, [[1, 2, 3], [2, 3, 1], [3, 1, 2]]]:
            f = [[[(rng.randrange(7), bool(rng.randrange(2))) for _ in range(n)]
                  for n in group] for group in shape]
            self.check(f, a)
