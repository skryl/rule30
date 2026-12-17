from itertools import product
import unittest

from research.queue_dial.factor.queue_dial_factor import plan, replay


class Factor(unittest.TestCase):
    def test_calendars(self):
        for n in (0, 2, 4):
            dates = set()
            for bits in product("01", repeat=n):
                s = plan("".join(bits), "1", "01")
                self.assertEqual(s.rate*s.other*s.size, s.common)
                self.assertEqual(s.rate % 2, 1)
                dates.add(s.stride*s.common)
            self.assertEqual(len(dates), 1)

    def test_actual(self):
        for w in ("", "00", "01", "10", "11", "0011", "1110"):
            _, _, _, event, edit = replay(w, "1", "01")
            self.assertEqual((event, edit),
                             (43, None) if w.count("1") % 2 else (None, 43))
