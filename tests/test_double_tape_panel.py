import unittest

from research.double_tape.panel.double_tape_panel import Panel, clock, slot
from research.general.orbits.orbits import sample


class PanelChecks(unittest.TestCase):
    def test_computed_arrival_and_borrow(self):
        x = Panel(256, 1, 2)
        held = x.replay(8)
        early = x.replay(8, shorten=True)
        self.assertEqual((held.before, held.after, held.signals), (256, 256, (0,)*9))
        self.assertEqual((early.before, early.after), (256, 255))
        self.assertEqual(early.signals, (1, 1, 1, 1, 1, 0, 0, 0, 0))

    def test_cones_are_nested(self):
        x = Panel(1111, 1, 1)
        a, b = x.crop(6), x.crop(24)
        self.assertEqual(a.data, b.data[16*(24-6):])
        self.assertEqual(a.start, b.start+16*(24-6))
        self.assertEqual(x.replay(6).after, 1110)

    def test_absolute_ray_and_intervention(self):
        x = Panel(0, 1, 2)
        row = x.crop(16)
        points = [(t, 202-t, 1) for t in (clock(1, k) for k in range(17))]
        self.assertEqual(sample(row, points, "python")[1], ["0"]*17)
        self.assertEqual(sample(row, points, "python", flip=(0, slot(1, 1)))[1], ["1"]*17)
        self.assertEqual(x.replay(16, shorten=True).after, 4**16-1)

    def test_distinct_distances_use_same_operand(self):
        a = Panel(12, 2, 2).crop(3)
        b = Panel(12, 2, 3).crop(3)
        diff = [i+a.start for i, (u, v) in enumerate(zip(a.data, b.data)) if u != v]
        self.assertEqual(diff, [slot(2, 2), slot(2, 3)])

    def test_immediate_and_invalid(self):
        self.assertEqual(Panel(3, 0, 0).replay(3).after, 2)
        with self.assertRaises(ValueError):
            Panel(3, 1, 0)
        with self.assertRaises(ValueError):
            Panel(3, 1, 1).replay(3, shorten=True)


if __name__ == "__main__":
    unittest.main()
