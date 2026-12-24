import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle import (
    SPEED, Reading, exact, launch, observe, pair, rear_date, trigger,
)


class SignedPairTest(unittest.TestCase):
    def test_same_active_cut(self):
        for b in (0, 1):
            with self.subTest(b=b):
                data = observe(pair(b), 598, 3)[1]
                self.assertEqual(data, Reading((1, b), 1, (1-b, b), b, (1-b, 1)))
        self.assertEqual(trigger(598), (9778, 9066))

    def test_long_rear(self):
        row = launch(0, 0, 0, 0, 0)
        data = observe(row, 430, 10)[1]
        self.assertEqual(data, Reading((5, 1), 1, (4, 1), 10, (4, 1)))

    def test_underflow(self):
        row = launch(0, 0, 0, 0, 0)
        self.assertEqual(observe(row, 435, 1)[1], Reading((0, 1), 0, None, None, None))

    def test_common_stock(self):
        rows = [pair(0), pair(1), exact(0, 0, 0)[0]]
        for row in rows:
            self.assertEqual(row.left, rows[0].left)
            self.assertEqual(row.start, 1-SPEED)
            self.assertEqual(row.right, "0")
            self.assertEqual(row.data[:SPEED+277], rows[0].data[:SPEED+277])

    def test_python_reference(self):
        row, bias = exact(0, 0, 0)
        data = observe(row, bias, 1, backend="python")[1]
        self.assertEqual(data, Reading((0, 0), 1, (0, 0), 0, (0, 1)))
        self.assertEqual(observe(row, bias, 1)[1], data)

    def test_dates(self):
        for r in range(4):
            t, site = rear_date(9406, r)
            d = 15*(445+53+r) + (208 if r == 0 else 259) + 1
            self.assertEqual(t, 823+15*445 + (1 << (9406+15*r)) - d)
            self.assertEqual(site, t-712)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            exact(0, 0, 1)
        with self.assertRaises(ValueError):
            trigger(-1)
        with self.assertRaises(ValueError):
            rear_date(0, 1)
        with self.assertRaises(ValueError):
            launch(0, 1, 0, 0, 11)


if __name__ == "__main__":
    unittest.main()
