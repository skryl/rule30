"""Every assignment and one generated veto on a shared physical program."""
import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import ARRIVE, LAND, load
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.tag_relay.veto.tag_relay_veto import seed
from research.tag_relay.twin.tag_relay_twin import ADMIT, PERIOD, PIN, cards, date, pattern, replay, report


class Commands(unittest.TestCase):
    def test_layout(self):
        for r, s, extra in ((0, 0, 0), (1, 7, 11), (9, 2, 3)):
            fs = cards(r, s, extra)
            n = len(seed("01", r, s))+5
            self.assertEqual(len(fs), n+13+extra)
            self.assertEqual(fs[n:-1:5], (report(False),)*len(fs[n:-1:5]))
            self.assertEqual(fs[n+1:-1:5], (report(True),)*len(fs[n+1:-1:5]))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "requires orbit_fast and preload_fast")
class Raw(unittest.TestCase):
    def test_profiles(self):
        self.assertNotEqual(pattern(False)[0], pattern(True)[0])
        self.assertNotEqual(pattern(False)[1], pattern(True)[1])
        for empty in (False, True):
            west = load(report(empty)[len(LAND):], "", "auto")
            for i in range(8):
                row = Row(west+packet(ARRIVE[i]), 4752-len(west), right="101101")
                _, (pin, cells) = sample(row, [(ADMIT-59241, PIN, 1), (PERIOD-59241, 0, 11)])
                self.assertEqual(int(pin), i == (1 if empty else 7))
                self.assertTrue(cells.startswith(packet(int(("33543654" if empty else "32143215")[i]))))

    @unittest.skipUnless(os.getenv("TAG_TWIN_FULL"), "set TAG_TWIN_FULL=1 for whole columns")
    def test_full(self):
        for bits, flip, marked, empty in (
            ("00", None, (), (36, 41)),
            ("11", None, (), (41,)),
            ("01", None, (30, 35, 40), ()),
            ("10", None, (), ()),
            ("10", 32, (), (36, 41)),
            ("01", 37, (30, 35), (41,)),
        ):
            with self.subTest(bits=bits, flip=flip):
                z = replay(seed(bits), flip=flip)
                self.assertEqual(z.marked, tuple(map(date, marked)))
                self.assertEqual(z.empty, tuple(map(date, empty)))


if __name__ == "__main__":
    unittest.main()
