import unittest

from research.copper_guard.harbor.copper_guard_harbor import BLOCK, LEFT, diagnosis, initial, offset, replay
from research.general.orbits.orbits import first
from research.general.rule30.rule30 import Row


class HarborTests(unittest.TestCase):
    def test_sensor(self):
        for v in range(3, 32, 4):
            for tail in ("", "101101111001"):
                row = Row(f"{v:05b}"[::-1] + tail, 1, LEFT, "0")
                hit = first(row, "00", 9, "python", site=1, vertical=True)[1]
                self.assertEqual(hit, offset(v) if offset(v) < 10 else None)

    def test_quiet(self):
        for r in ("01", "10", "11"):
            row = Row(f"{BLOCK:031b}"[::-1] + r + "010001111", 1, LEFT, "101")
            self.assertIsNone(first(row, "00", 1000, "python", site=1, vertical=True)[1])

    def test_literal(self):
        a, b = initial(), initial(1)
        self.assertEqual((a.left, a.right, a.start), (b.left, b.right, b.start))
        self.assertEqual([i+1 for i, (u, v) in enumerate(zip(a.data, b.data)) if u != v], [44])
        self.assertEqual(diagnosis(0), [(2560, 2604)])
        self.assertEqual(diagnosis(12), [(2560, 2603)])
        self.assertEqual(diagnosis(8), [])

    def test_ordinary(self):
        hot, cold = replay(), replay(1)
        self.assertEqual((hot.hit, hot.seal), (15976, None))
        self.assertEqual((cold.hit, cold.seal), (None, 150))
        self.assertEqual((hot.returns[5], cold.returns[5]), (8, 5))
        self.assertGreater(len(cold.returns), 32)

    def test_fork(self):
        for value, hit, seal in ((0, None, 19190), (4, 13816, None), (12, None, 13950)):
            case = replay(edit=value)
            self.assertEqual((case.hit, case.seal), (hit, seal))
            self.assertEqual(case.returns[5], 8)
