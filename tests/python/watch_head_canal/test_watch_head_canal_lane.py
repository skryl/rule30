from unittest import TestCase

from research.watch_head_canal.lane.watch_head_canal_lane import check_gate, commands, cone, layout, ordinary


class CanalLane(TestCase):
    def test_dimensions(self):
        self.assertEqual(layout(), (18, 63810, 2616743, 2552946, 2680566, 8297001))
        for m in (0, 2, 10**16):
            p, t, b, q, bit, report = layout(m, 9)
            self.assertEqual((bit-q, b+13, report-layout(m)[-1]), (2*t, q+t, 129*9))
            self.assertEqual((t, p % 533), (3545*p, 18))
            self.assertGreater(report, 130*t)

    def test_positions(self):
        for m, n in ((0, 0), (1, 23), (10**8, 3)):
            p, t, _, q, _, _ = layout(m, n)
            self.assertEqual(list(commands(m, n)), [
                ("10", 0, 1, q+17, 1), ("01", 385*p, 4, q+12+385*p, 0),
                ("1", 409*p, 7, q+7+409*p, 1), ("1", t, 10, q+t, 1)])

    def test_single_cell(self):
        x, y = cone(0), cone(1)
        self.assertEqual(x.data[:-1], y.data[:-1])
        self.assertEqual(x.data[-1]+y.data[-1], "01")
        self.assertEqual(x.start+len(x.data)-1, 2*63810)
        self.assertEqual(x.right, y.right)
        self.assertEqual(len(x.right), 36)

    def test_unedited(self):
        self.assertEqual(ordinary(), ("1011", 0xA23800))
        self.assertEqual(ordinary(0), ("1010", 0xA3E800))

    def test_edits(self):
        self.assertEqual(ordinary(1, "head"), ("1000", 0x4E82F5))
        self.assertEqual(ordinary(1, "parent"), ("1010", 0xAB09EE))
        self.assertEqual(ordinary(1, "late"), ("1010", 0xA8C800))

    def test_gate(self):
        self.assertEqual(check_gate(0xA23800), ("packet", 24))
        for key in (0xA22800, 0xA3E800, 0xA8C800):
            self.assertEqual(check_gate(key), ("lock", 13))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            layout(-1)
        with self.assertRaises(ValueError):
            ordinary(2)
