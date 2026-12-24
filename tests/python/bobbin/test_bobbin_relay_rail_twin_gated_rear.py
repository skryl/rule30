import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_rear import (
    WIDTH, alarm, command, grid, launch, monitor, observe, pair,
)
from research.general.orbits.orbits import EXE


class GatedRearTest(unittest.TestCase):
    def test_shared_supply(self):
        rows = [pair(a, b, k) for a in (0, 1) for b in (0, 1) for k in (0, 1)]
        fixed = "".join(str(rows[0][s]) for s in range(1, 377))
        for row in rows:
            self.assertEqual(row.start, 1)
            self.assertEqual(row.left, rows[0].left)
            self.assertEqual(row.right, "0")
            self.assertEqual(len(row.left), WIDTH)
            self.assertEqual(int(row.left[::-1], 2), command("11"))
            self.assertEqual(row.data[:376], fixed)

    def test_both_markers(self):
        for a in (0, 1):
            for b in (0, 1):
                row = pair(a, b, 1)
                _, data = observe(row, 3, 225)
                self.assertEqual(data[:5], (221, a, b, b, ("01", "10")[b]))
                self.assertEqual(data.visits, tuple((221 + r*(1-2*b), b) for r in range(3)))

    def test_retain_and_read(self):
        for b in (0, 1):
            row = pair(1, b, 1, ("10",), "00")
            _, data = observe(row, 5, 225)
            self.assertEqual(data.visits, ((221, b),) + ((221-b, 1),)*4)
            self.assertEqual(monitor(row, 7)[1], "1111111")

    def test_larger_rear(self):
        row = launch(0, 0, 0, 0, 0, ("10",))
        _, data = observe(row, 4, 70)
        self.assertEqual((data.front, data.rear), (57, 10))
        self.assertEqual(data.visits, ((57, 1), (56, 1), (55, 1), (54, 1)))

    def test_python_reference(self):
        row = grid(0, 0, 0, ("10",))
        data = observe(row, 2, 70, backend="python")[1]
        self.assertEqual(data[:5], (67, 1, 0, 0, "01"))
        self.assertEqual(data.visits, ((67, 0), (67, 1)))
        self.assertEqual(data, observe(row, 2, 70)[1])

    @unittest.skipUnless(EXE.is_file(), "long replay needs orbit_fast")
    def test_debit(self):
        for r, front in ((0, 57), (10, 67)):
            row = launch(0, 0, 0, 0, r, ("10",))
            index = front + (r == 10)
            self.assertEqual(monitor(row, index+1)[1], "1"*index + "0")
        self.assertEqual(alarm(57), (79509, -34054))

    def test_validation(self):
        with self.assertRaises(ValueError):
            grid(0, 1, 0)
        with self.assertRaises(ValueError):
            launch(0, 0, 0, 0, 11)
        with self.assertRaises(ValueError):
            observe(pair(0, 0, 0), 0, 70)


if __name__ == "__main__":
    unittest.main()
