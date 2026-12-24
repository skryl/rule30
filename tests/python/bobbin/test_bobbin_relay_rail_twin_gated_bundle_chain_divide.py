"""Forward cell tests of the recurring division bridge."""

import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide import (
    Output, compact, diagonal, exact, front_at, inverse, observe, pin,
)


class TestDivide(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [compact(a) for a in (1, 2)]

    def test_binary(self):
        for a, row in enumerate(self.rows, 1):
            with self.subTest(a=a):
                out = observe(row, 787, 2, 2)[1]
                self.assertEqual(out.total, a//2)
                self.assertEqual(out.pins, (1-a%2, a%2))

    def test_shared_exterior(self):
        x, y = self.rows
        self.assertEqual(len(x.data), 87110)
        self.assertEqual(len(y.data), len(x.data))
        self.assertEqual((x.left, x.right, x.start), (y.left, y.right, y.start))

    def test_locations(self):
        self.assertEqual(pin(2, 0), (1, 278))
        self.assertEqual(pin(2, 1), (2881, 26641))
        self.assertEqual(front_at(787, 2, 2, 0), (52453, 76344))

    def test_forward_reference(self):
        self.assertEqual(observe(self.rows[1], 787, 2, 2, backend="python")[1], Output(1, (1, 0)))

    def test_inverse_reference(self):
        for width, ticks in ((17, 22), (5287, 513)):
            data = ((1 << width)-1)//7
            self.assertEqual(inverse(data, width, ticks), inverse(data, width, ticks, "python"))

    def test_unit_divisor(self):
        row, bias = exact(0, 0, 1, 0)
        self.assertEqual(observe(row, bias, 1, 0)[1], Output(0, (1,)))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            pin(1, 1)
        with self.assertRaises(ValueError):
            front_at(0, 0, 0, 0)
        with self.assertRaises(ValueError):
            diagonal(0, 9, 25)
        with self.assertRaises(ValueError):
            exact(1, 3, 2, 2)


if __name__ == "__main__":
    unittest.main()
