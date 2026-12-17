import unittest

from research.general.branches.branch import INVERSE_EXE
from research.tag_relay_apex.beat.tag_relay_apex_beat import baseline
from research.tag_relay_apex.guardian.tag_relay_apex_guardian import PERIOD, board
from research.tag_relay_apex.loss_detect.tag_relay_apex_loss_detect import missed
from research.tag_relay_apex.rescue.tag_relay_apex_rescue import classify, clock, columns, detect, offsets, replay


class Rescue(unittest.TestCase):
    def test_clock_template(self):
        self.assertEqual(offsets(), (0, 19, 424, 515, 617, 1017, 1418, 1819, 2219,
                                     2526, 2925, 3316, 3712, 4106))
        for m in (0, 5, 372):
            a = offsets(m)
            self.assertTrue(all(baseline(t) and missed(t) for t in a))
            self.assertTrue(all(y-x <= 401 for x, y in zip(a[2:], a[3:])))
            word = "".join(str(missed(t)) for t in range(a[-1]+1))
            self.assertEqual(clock(word, m), (0,))
            self.assertEqual(clock(word[:-1], m), ())
            self.assertEqual(classify(word, "1"*2076, m), ((0, "nick"),))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_mixed(self):
        self.assertEqual(replay("1", 6, blank=range(4), nick=[4], right="101101"),
                         ((51366, "blank"), (68488, "nick"), (85610, "pass")))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_all_blank(self):
        self.assertEqual(replay("1", 5, blank=range(5)),
                         ((51366, "blank"), (68488, "blank")))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_initial_phases(self):
        for i in range(16):
            a, b = columns(board(i, 2, right="101011"), PERIOD, 1, blank=[0])
            self.assertEqual(clock(a), (0,))
            self.assertEqual(a[2115], "0")
            self.assertEqual(b[2075], "0" if i == 5 else "1")
            self.assertEqual(detect(a, b), (0,) if i == 5 else ())
            self.assertEqual(classify(a, b), ((0, "blank"),) if i == 5 else ())

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_live_control(self):
        self.assertEqual(replay("10", 4, nick=[1, 2], blank=[0, 3]), ())


if __name__ == "__main__":
    unittest.main()
