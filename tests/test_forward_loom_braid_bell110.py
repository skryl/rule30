import unittest

from research.forward_loom_braid.bell110.forward_loom_braid_bell110 import board, replay


class TestBraidBell110(unittest.TestCase):
    def test_cycle(self):
        trace = replay(120, right="001101", target="1100011")
        self.assertEqual(tuple(k.state for k in trace.laps),
                         ("111", "001", "010", "000")*30)
        self.assertEqual(trace.alarms, tuple(156*k+17 for k in range(30)))

    def test_contacts(self):
        for k in (0, 4, 8):
            original = replay(k+4)
            a, b = original.laps[k:k+2]
            self.assertEqual((a.packet, b.packet), ("000", "000"))
            self.assertEqual((a.wire, b.wire), (1, 0))
            self.assertEqual((a.result, b.result), ("001", "010"))
            for j in (k, k+1):
                changed = replay(k+12, flip=[j], target="01101")
                target = "010" if j == k else "001"
                self.assertEqual(changed.laps[j].result, target)

    def test_inert(self):
        x = replay(12)
        y = replay(12, flip=[2, 3, 6, 7, 10, 11])
        self.assertEqual(tuple(z.result for z in x.laps),
                         tuple(z.result for z in y.laps))

    def test_start(self):
        for i, s in enumerate(("111", "001", "010", "000")):
            trace = replay(5, start=s, east="10110", right="0101", backend="python")
            self.assertEqual(trace.alarms[0], 39*((-i) % 4)+17)

    def test_board(self):
        x, y = board(3), board(3, start="001")
        self.assertEqual(x.start, -171)
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [5, 7])
        self.assertEqual(replay(0).laps, ())
        with self.assertRaises(ValueError):
            replay(1, start="101")


if __name__ == "__main__":
    unittest.main()
