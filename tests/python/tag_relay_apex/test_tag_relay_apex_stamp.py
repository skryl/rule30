import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE, cone
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_lane import board
from research.tag_relay_apex.stamp.tag_relay_apex_stamp import LEFT, REGISTER, detect, pattern, replay


class ApexStamp(unittest.TestCase):
    def test_constant_word(self):
        self.assertEqual((LEFT, len(REGISTER)), (149961, 29))
        target = pattern()
        self.assertEqual(target, cone(board(5), -LEFT, 29))
        self.assertEqual(detect(Row(target, -LEFT, "010", "100"), 0)[1], (0,))
        flip = str(int(target[0]) ^ 1) + target[1:]
        self.assertEqual(detect(Row(flip, -LEFT), 0)[1], ())
        with self.assertRaises(ValueError):
            detect(Row(target, -LEFT), -1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_table(self):
        for i, dates in [(1, (541678,)), (5, (0,)), (0, ())]:
            _, end, hits = replay(i)
            self.assertGreater(end, 541678)
            self.assertEqual(hits, dates)


if __name__ == "__main__":
    unittest.main()
