import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.tag_relay_apex.guardian.tag_relay_apex_guardian import PERIOD, board
from research.tag_relay_apex.rescue.tag_relay_apex_rescue import columns
from research.tag_relay_apex.solo.tag_relay_apex_solo import LATE, classify, detect, offsets, replay


class Solo(unittest.TestCase):
    def test_guard_geometry(self):
        def bit(t):
            return stock(-151+10*(t-662))

        self.assertEqual([t for t in range(101) if all(bit(t+j) for j in LATE)], [0])
        self.assertEqual((bit(2075), bit(2076)), (1, 0))
        for m in (9, 372):
            p = offsets(m)
            self.assertTrue(all(bit(j) for j in p if j >= 2282))
            self.assertTrue(all(y-x <= 415 for x, y in zip(p[1:], p[2:])))
            self.assertEqual(p[1], 437)
            self.assertTrue(2138+395*m+22 <= p[-1])

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_visited_statuses(self):
        result = replay("1", 6, blank=[0, 2, 3], nick=[1, 4], right="10110001")
        self.assertEqual(result, ((51366, "blank"), (68488, "nick"), (85610, "pass")))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_uninterrupted_complete_loss(self):
        self.assertEqual(replay("1", 5, blank=range(5)), ((51366, "blank"), (68488, "blank")))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_ordinary_including_six(self):
        for i in range(16):
            _, c = columns(board(i, 2, right="1001010"), PERIOD, 1, blank=[0], m=10)
            self.assertEqual(c[2075:2077], "00" if i == 5 else "10")
            self.assertEqual(classify(c[:offsets()[-1]]), ())
            self.assertEqual(detect(c[:PERIOD+offsets()[-1]]), (0,) if i == 5 else ())


if __name__ == "__main__":
    unittest.main()
