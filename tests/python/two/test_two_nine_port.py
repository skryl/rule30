import itertools
import unittest

from research.two.nine.two_nine import codes
from research.two.nine_pair.two_nine_pair import keys, step
from research.two.nine_port.two_nine_port import PINS, payload, prefix, replay, table


class PortTests(unittest.TestCase):
    def test_all_pairs_differ_only_at_literals(self):
        start, _ = prefix([keys("inc")], 0, 0)
        for x, y in itertools.product(range(3), repeat=2):
            installed, windows = prefix([keys("inc")], x, y)
            self.assertEqual(windows, [(39, -18, 14), (598, -276, 14)])
            self.assertEqual(installed.start, start.start)
            changes = {i+start.start for i, (a, b) in enumerate(zip(start.data, installed.data)) if a != b}
            self.assertEqual(changes, {j for i, j in enumerate(PINS) if (x+4*y) >> i & 1})
            self.assertEqual(replay((), x, y, "python"), [(x, y)])

    def test_traces_from_the_same_four_bits(self):
        program = [("move", False), ("move", False), ("branch", False),
                   ("swap", True), ("inc", True), ("carryOne", False)]
        word = [keys(*op) for op in program]
        for x, y in itertools.product(range(3), repeat=2):
            expected = [(x, y)]
            for op in program:
                expected.append(step(*op, *expected[-1]))
            self.assertEqual(replay(word, x, y), expected)

    def test_tables_with_repeated_outputs(self):
        f = (8, 2, 1, 4, 6, 7, 2, 3, 5)
        part = table(f)
        self.assertEqual(len(codes(part)), 387)
        for s in range(9):
            x, y = s % 3, s//3
            self.assertEqual(replay([part], x, y), [(x, y), (f[s] % 3, f[s]//3)])

    def test_invalid(self):
        for x in (-1, 3, True, "2"):
            with self.assertRaises(ValueError):
                payload(x, 1)
            with self.assertRaises(ValueError):
                payload(1, x)
        for f in (range(8), range(10), [9]*9, [False]*9):
            with self.assertRaises(ValueError):
                table(f)
