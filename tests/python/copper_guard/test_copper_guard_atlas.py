import unittest

from research.copper_guard.atlas.copper_guard_atlas import code, controller, program, replay


class GuardAtlas(unittest.TestCase):
    def test_all_binary_functions(self):
        stamps = set()
        for fn in range(16):
            bits = f"{fn:04b}"
            for i in range(4):
                x = f"{i:02b}"[::-1]
                run = replay(bits, x, 5)
                self.assertEqual(run.first_empty is not None, bits[i] == "1")
                self.assertEqual(run.repeat is not None, bits[i] == "0")
                self.assertEqual(len(program(bits, x)), 12)
                stamps.add((run.expanded_at, run.rank))
        self.assertEqual(len(stamps), 1)

    def test_nullary_and_unary(self):
        self.assertIsNone(replay("1", "").repeat)
        self.assertIsNone(replay("0", "").first_empty)
        for x in "01":
            self.assertEqual(controller("10", x)[1], 1-int(x))

    def test_sizes(self):
        self.assertEqual(len(code("1010", "00")[0]), len(code("0000", "11")[0]))
        with self.assertRaises(ValueError):
            code("10", "00")
        with self.assertRaises(ValueError):
            code("0011", "11", 2)
