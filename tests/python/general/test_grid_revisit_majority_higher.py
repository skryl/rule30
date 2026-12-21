import unittest

from research.general.grid_revisit import grid_revisit_majority_higher as h


class HigherArithmetic(unittest.TestCase):
    def test_pins(self):
        weights = (1, 2, 4, 8, 16)
        for panel in (h.ADD, h.INCREMENT):
            for mode in (0, 1):
                launch = h.install(weights, panel, mode)
                base = launch.row(0)
                self.assertEqual(len(base.data), launch.cut+h.digit.WIDTH[mode]+panel.width)
                self.assertEqual(base.start+len(base.data), 1)
                for j, pin in enumerate(launch.pins):
                    row = launch.row(1 << j)
                    diff = [i+row.start for i, (x, y) in
                            enumerate(zip(row.data, base.data)) if x != y]
                    self.assertEqual([pin], diff)
                    self.assertEqual(row.data[pin-row.start], "1")

    def test_digits(self):
        for mode in (0, 1):
            for value in range(32):
                with self.subTest(mode=mode, value=value):
                    self.check_board((1, 2, 4, 8, 16), value, mode)

    def test_weighted(self):
        for mode in (0, 1):
            for value in (0, 1, 3, 7, 9, 14, 15):
                with self.subTest(mode=mode, value=value):
                    self.check_board((0, 5, 3, 41), value, mode)

    def test_python(self):
        self.check_board((1, 4, 8), 7, 0, "python")

    def check_board(self, weights, value, which, backend="auto"):
        count = sum(w*((value >> j) & 1) for j, w in enumerate(weights))
        i = count // 4
        b = (count >> which) & 1
        p, r = i & 1, i >> 1 & 1
        for edit in (None, 0):
            v = b ^ (edit is not None)
            _, add = h.observe(weights, value, h.ADD, which, edit=edit, backend=backend)
            total = p+r+v
            self.assertEqual((1-b, total%2, total%2, total//2), add)
            _, inc = h.observe(weights, value, h.INCREMENT, which, edit=edit, backend=backend)
            self.assertEqual((i+v)%8, inc[1]+2*inc[3]+4*inc[5])
            self.assertEqual((1-b, 1-(v & p), v & p & r), (inc[0], inc[2], inc[4]))
        _, moved = h.observe(weights, value, h.INCREMENT, which, edit=4, backend=backend)
        self.assertEqual(1-((i+b) >> 2 & 1), moved[-1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            h.install((1,), which=2)
        with self.assertRaises(ValueError):
            h.observe((1,), 2)
        with self.assertRaises(ValueError):
            h.observe((1,), 1, edit=5)
