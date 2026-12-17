import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.bell110_link.forward_loom_braid_bell110_link import COPY, FLIPS, board, check_data, replay
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Link(unittest.TestCase):
    def test_data(self):
        check_data()

    def test_joint(self):
        x, y = board(0), board(1)
        self.assertEqual(x.start, y.start)
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b], [45])
        on, off = replay(1), replay(0)
        self.assertEqual((on.first_taps, on.read_taps, on.child_taps), ("0110",)*3)
        self.assertEqual((on.arrival, on.literal), ("11001", "0110"))
        self.assertEqual((on.gates, off.gates), ((176, 255), (176, 95)))
        self.assertEqual((on.alarm, off.alarm), (21479, None))

    def test_late_copy(self):
        self.assertEqual(COPY, (2914, 2907, 2906, 2903))
        for edit in FLIPS:
            with self.subTest(edit=edit):
                r = replay(1, flip=edit)
                self.assertEqual((r.gates, r.alarm), ((176, 95), None))
                self.assertEqual(r.starts_checked, 22001)


if __name__ == "__main__":
    unittest.main()
