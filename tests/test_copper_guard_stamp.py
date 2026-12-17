import unittest

from research.compass_queue.flare.compass_queue_flare import bit
from research.copper_guard.stamp.copper_guard_stamp import Fix, frames, record, replay
from research.coupler.wicket.coupler_wicket import LEFT, mounted
from research.general.rule30.rule30 import Row


class GuardStampTests(unittest.TestCase):
    def test_marker(self):
        word = "0001000110"
        background = "".join(bit(j) for j in range(152))
        self.assertNotIn(word, background)
        self.assertIn(word[1:], background)

    def test_fixed_station(self):
        for word, n, low in ((0, 0, 220), (7, 1, 44), (4375, 0, 2101)):
            row = mounted(f"{word:b}"[::-1], n)
            self.assertEqual(replay(row, 40, 26, low)[1:], (low, low+45))

    def test_all_phases_and_aliases(self):
        row = Row("01010001000110", -17, LEFT, "1101")
        site, width = 0, 20
        _, trace = record(row, site, width+31)
        batch = list(frames(trace, width))
        for t, value in enumerate(batch):
            self.assertEqual(value, next(frames(trace[t:t+width+20], width)))
        self.assertEqual(batch[0], Fix(17, 0, True))
        self.assertEqual(replay(row, site, width, 100)[1:],
                         replay(row, site, width, 100, "python")[1:])

    def test_release_at_start(self):
        row = Row("011011", 12, LEFT, "01")
        for site in (15, 16, 30):
            self.assertEqual(replay(row, site, 18, 0)[1:], (0, 37))
