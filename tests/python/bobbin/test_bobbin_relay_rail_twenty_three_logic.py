"""Check linear literal layout and ordinary orbit evaluation."""
from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic as logic


class TestLogic(TestCase):
    def check(self, f, assignment):
        length = sum(map(len, f))
        size = length + len(f)
        for outer in (False, True):
            lay = logic.compile_formula(outer, f)
            x = lay.install(assignment)
            self.assertEqual(x, logic.seed(outer, f, assignment))
            self.assertEqual(x.start, -logic.time(f))
            self.assertEqual(len(x.data), 73 + 144 * length + 186 * len(f))
            self.assertLessEqual(len(x.data), 73 + 186 * size)
            self.assertLessEqual(lay.ticks, 33 + 120 * size)
            self.assertEqual([k for _, k in lay.inputs], [k for c in f for k, _ in c])
            self.assertEqual(len(set(z for z, _ in lay.inputs)), length)
            flips = {z for z, k in lay.inputs if assignment[k]}
            self.assertEqual(flips, {j + x.start for j, (a, b) in
                                     enumerate(zip(lay.blank.data, x.data)) if a != b})
            _, value = logic.observe(lay, assignment)
            self.assertEqual(value, logic.eval_formula(outer, f, assignment))

    def test_empty_and_single(self):
        for f in ([], [[]], [[], []], [[("x", False)]], [[("x", True)]]):
            for x in [False, True]:
                self.check(f, {"x": x})

    def test_signed_repeated_and_distinct(self):
        f = [[("x", True), ("y", False)], [("z", False), ("x", False)],
             [("y", True), ("x", True), ("x", True)]]
        for a in product([False, True], repeat=3):
            self.check(f, dict(zip("xyz", a)))

    def test_wide_and_tall(self):
        rng = Random(303)
        a = {i: bool(rng.randrange(2)) for i in range(5)}
        for sizes in ([40], [1] * 25, [4, 2, 1, 7, 3], [2, 4, 0, 5]):
            f = [[(rng.randrange(5), bool(rng.randrange(2))) for _ in range(n)] for n in sizes]
            self.check(f, a)
