import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_stream import (
    START, WIDTH, Reading, exact, front_at, launch, observe, pair, rear_at,
)


class CounterStreamTest(unittest.TestCase):
    orders = ("B+", "A+", "B-", "A-", ".")

    @classmethod
    def setUpClass(cls):
        cls.rows = [pair(b, cls.orders) for b in (0, 1)]

    def test_data_dependent_first_instruction(self):
        for b, row in enumerate(self.rows):
            with self.subTest(b=b):
                x, y = 1-b, b
                expected = ((x, y), (x, y+1), (x+1, y+1), (x+1, y),
                            (x, y), (x, y), (x, y))
                self.assertEqual(observe(row, 787, 1, 6)[1], Reading(1, b, expected))

    def test_common_exterior(self):
        low, high = self.rows
        self.assertEqual(low.left, high.left)
        self.assertEqual(low.start, high.start)
        self.assertEqual(low.start, 1-START-WIDTH*len(self.orders))
        width = 1-low.start+277
        self.assertEqual(low.data[:width], high.data[:width])

    def test_rear_not_replaced_by_sign(self):
        row = launch(0, 0, 0, 0, 0, ("B-", "B-", "A-"))
        self.assertEqual(observe(row, 619, 10, 3)[1],
                         Reading(1, 0, ((4, 10), (4, 9), (4, 8), (3, 8))))

    def test_underflow(self):
        row = launch(0, 0, 0, 0, 0)
        self.assertEqual(observe(row, 624, 1, 0)[1], Reading(0, None, ()))

    def test_python_reference(self):
        row, bias = exact(0, 0, 0, ("A+",))
        result = observe(row, bias, 0, 1, backend="python")[1]
        self.assertEqual(result, Reading(1, 1, ((0, 0), (1, 0))))
        self.assertEqual(result, observe(row, bias, 0, 1)[1])

    def test_dates(self):
        self.assertEqual(front_at(787, 0, 0), (13903, 11309))
        for k in range(3):
            for r in range(3):
                t, site = rear_at(14781, k, r)
                self.assertEqual(t, 28 + (1 << (14781+WIDTH*k)) - 15*(35+21*k+r)-1)
                self.assertEqual(site, t-2594-WIDTH*k)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            observe(self.rows[0], 787, -1, 0)
        with self.assertRaises(ValueError):
            front_at(0, -1, 1)
        with self.assertRaises(ValueError):
            rear_at(14781, 1, -1)
        with self.assertRaises(ValueError):
            exact(0, 1, 0)


if __name__ == "__main__":
    unittest.main()
