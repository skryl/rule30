import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.bell110_dock.forward_loom_braid_bell110_dock import PERIOD, board, replay
from research.general.orbits.orbits import EXE


class Arguments(unittest.TestCase):
    def test_empty(self):
        self.assertEqual(board(0, 1).data, "000000001")
        self.assertEqual(replay(0, 0, target="1110", backend="python")[1], ())
        with self.assertRaises(ValueError):
            board(0, 2)
        with self.assertRaises(ValueError):
            replay(0, flip=[0])


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_one_cell(self):
        x = board(2, 0, east="01011")
        y = board(2, 1, east="01011")
        self.assertEqual(x.start, -9-2*PERIOD)
        self.assertEqual([i+x.start for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [-1])

    def test_both(self):
        for d in (0, 1):
            _, trace = replay(2, d, east="01011", right="0011")
            for k, lap in enumerate(trace):
                self.assertEqual((lap.tick, lap.wire, lap.used, lap.returned),
                                 (k*PERIOD, d, d, d))
                self.assertEqual(lap.vertical, "000000" if d else "000001")

    def test_break(self):
        _, trace = replay(4, 0, flip=[1], east="10101", right="10011", target="001101")
        self.assertEqual([p.wire for p in trace], [0, 0, 1, 1])
        self.assertEqual([p.vertical for p in trace], ["000001", "000000", "000000", "000000"])

    def test_reset(self):
        _, trace = replay(3, 1, flip=[0, 2])
        self.assertEqual([p.returned for p in trace], [0, 0, 1])


if __name__ == "__main__":
    unittest.main()
