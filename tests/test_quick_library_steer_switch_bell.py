from itertools import product
import unittest

from research.quick_library.steer_switch_bell.quick_library_steer_switch_bell import PINS, install, listen, origin, replay


class SwitchBell(unittest.TestCase):
    def test_empty(self):
        self.assertEqual(replay([], 0, backend="python")[1:], (0, 523))
        self.assertEqual(replay([], 1)[1:], (1, None))

    def test_single_cell(self):
        for offset, a, b in PINS.values():
            x, y = [install([op, "toggle", "keep"], 1) for op in (a, b)]
            self.assertEqual(x.left, y.left)
            self.assertEqual(x.right, y.right)
            self.assertEqual([i+1 for i, (u, v) in enumerate(zip(x.data, y.data)) if u != v],
                             [origin(3)-offset])

    def test_every_subset(self):
        for w in product("01", repeat=3):
            word = "".join(w)
            ordinary = listen(word)[1:]
            self.assertEqual(ordinary, listen(word, diagnostic=True)[1:])
            self.assertEqual(ordinary[1] is not None, "1" in word)

    def test_repeated(self):
        for diagnostic in (False, True):
            self.assertEqual(listen("00000", diagnostic=diagnostic)[1:], (1, None))
            for word in ("00100", "10001"):
                self.assertEqual(listen(word, diagnostic=diagnostic)[1:], (0, 26824))

    def test_mixed_inputs(self):
        ops = ["erase", "keep", "toggle", "keep"]
        self.assertEqual(replay(ops, 1, "101101")[1:], (1, None))
        altered = replay(ops, 1, "11010101", edits=[(0, "load"), (1, "and"), (3, "and")])
        self.assertEqual(altered[1], 0)
        self.assertIsNotNone(altered[2])
        with self.assertRaises(ValueError):
            replay(ops, 1, edits=[(0, "load"), (0, "load")])
