import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import (
    RAW, WIDTH, alarm, exact, launch, monitor, observe, pair, rear_date,
)


class DoubleTransferTest(unittest.TestCase):
    def test_modified_zero(self):
        for a in (0, 1):
            for b in (0, 1):
                with self.subTest(a=a, b=b):
                    row = pair(a, b, 1)
                    _, data = observe(row, 3, 4, bias=220)
                    self.assertEqual(data[:7], (221, a, b, b, 1-b, b, b))
                    self.assertEqual(data.visits, ((1, 1), (0, 1)) if b else
                                     ((1, 0), (1, 1), (0, 1)))
                    self.assertEqual(monitor(row, 3-b, 220)[1], "10" if b else "110")
        self.assertEqual(alarm(0, 220), (4963, 3006))
        self.assertEqual(alarm(1, 220), (6328, 2413))

    def test_large_rear(self):
        for r in (0, 3, 9, 10):
            j = 10-r
            row = launch(0, 0, 0, 0, r, ("10",), "00")
            _, data = observe(row, 4, 12, bias=52+r)
            self.assertEqual((data.front, data.rear, data.saved_rear), (57+r, j, j))
            self.assertEqual(data.visits, ((5, int(j != 0)),) + ((5-int(j != 0), 1),)*3)

    def test_failed_initial_debit(self):
        row = launch(1, 0, 0, 0, 0)
        self.assertEqual(monitor(row, 1, 57)[1], "0")
        data = observe(row, 2, 12, bias=57)[1]
        self.assertEqual(data.visits, ((0, 1),))
        self.assertEqual(data.saved_rear, 10)

    def test_common_stock(self):
        rows = [pair(a, b, 1) for a in (0, 1) for b in (0, 1)]
        for row in rows:
            self.assertEqual(row.start, 1-WIDTH)
            self.assertEqual(row.left, rows[0].left)
            self.assertEqual(row.right, "0")
            self.assertEqual(row.data[:WIDTH+277], rows[0].data[:WIDTH+277])
            self.assertEqual(int(row.data[WIDTH:WIDTH+277], 2), RAW)

    def test_python_reference(self):
        row, bias = exact(0, 0, 0)
        data = observe(row, 2, 2, bias=bias, backend="python")[1]
        self.assertEqual((data.front, data.saved_rear), (67, 0))
        self.assertEqual(data.visits, ((0, 0), (0, 1)))
        self.assertEqual(data, observe(row, 2, 2, bias=bias)[1])

    def test_forward_dates(self):
        for index in range(3):
            t, site = rear_date(1707, index)
            self.assertEqual(t, 313 + (1 << (1707+15*index)) - (357+15*index))
            self.assertEqual(site, t+1)

    def test_validation(self):
        with self.assertRaises(ValueError):
            exact(1, 0, 2)
        with self.assertRaises(ValueError):
            alarm(-1)
        with self.assertRaises(ValueError):
            observe(pair(0, 0, 0), 0, 4)
        with self.assertRaises(ValueError):
            rear_date(300, 0)


if __name__ == "__main__":
    unittest.main()
