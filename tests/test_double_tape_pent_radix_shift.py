import os
import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.radix_shift.double_tape_pent_radix_shift import controls, replay, source
from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR
from research.general.orbits.orbits import EXE


full = unittest.skipUnless(os.getenv("RADIX_SHIFT_FULL") == "1", "set RADIX_SHIFT_FULL=1")


def alarms(start, turns):
    return tuple(ANCHOR+PERIOD*k for k in range(start, turns))


class ScheduleTests(unittest.TestCase):
    def test_literals(self):
        body = controls((0, 0))
        self.assertEqual(len(body), 551)
        self.assertEqual(body[231], 10131)
        for d in product((0, 1), repeat=2):
            other = controls(d)
            self.assertEqual([(i, a ^ b) for i, (a, b) in enumerate(zip(body, other)) if a != b],
                             [(73+157*k, 1 << 14) for k, bit in enumerate(d) if bit])

    def test_appendants(self):
        self.assertEqual(source("0011", "0101"), ("", "", "01", "", "1", "", "11", ""))

    def test_validation(self):
        for x, y, a, n, edits in (("", "", "", 1, ()), ("1", "", "1", 1, ()), ("2", "0", "", 1, ()),
                                   ("1", "0", "10", 1, ()), ("1", "1", "1", 0, ()),
                                   ("0", "0", "1", 5, ((0, 7),)), ("1", "1", "", 2, ((1, 5),))):
            with self.assertRaises(ValueError):
                replay(x, y, a, turns=n, flips=edits)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class OrbitTests(unittest.TestCase):
    def test_placement(self):
        for u, v in product("01", repeat=2):
            for state, nxt in (("", "000"), ("01", "100"), ("1", u+v+"0"), ("11", "1"+u+v)):
                r = replay(u, v, state, turns=1, right="001001101")
                self.assertEqual(r.packets[-1], nxt)
                self.assertEqual(r.pins[0][3::2], u+v+"0")
                self.assertEqual(r.pins[0][4::2], nxt)

    def test_capacity(self):
        r = replay("10", "11", turns=4)
        self.assertEqual(r.packets, ("110", "111", "110", "101", "010"))
        self.assertEqual(r.pins[2][:2], r.pins[0][6]+r.pins[0][8])

    @full
    def test_steering(self):
        for yz, due in (("00", 2), ("01", 4), ("10", 7), ("11", 6)):
            flips = [(0, j) for j, v in zip((6, 8), yz) if v == "0"]
            r = replay("10", "11", turns=7, flips=flips, scan=True)
            self.assertEqual(r.packets[1], "1"+yz)
            self.assertEqual(r.packets[2], yz+"0")
            self.assertEqual(r.pins[2][:2], yz)
            self.assertEqual(r.pins[2][3::2], "010")
            self.assertEqual(r.starts, alarms(due, 7))
            self.assertEqual(r.pins[0][-1], "1")
            if yz == "10":
                self.assertEqual(r.packets[2:7], ("100", "010", "100", "110", "100"))

    @full
    def test_pulse_edits(self):
        for h, j in product("01", repeat=2):
            for u, v in product("01", repeat=2):
                start = (h+j).rstrip("0")
                flips = [(0, t) for t, a in ((3, u), (5, v)) if a == "1"]
                r = replay("0", "0", start, turns=1, flips=flips)
                self.assertEqual(r.packets[1], replay(u, v, start, turns=1).packets[1])

    @full
    def test_independent_dates(self):
        for x, y, n in (("01", "01", 2), ("01", "10", 4), ("10", "01", 6)):
            r = replay(x, y, turns=7, scan=True)
            self.assertEqual(r.starts, alarms(n, 7))
        self.assertEqual(r.pins[0], "110110100")
        self.assertEqual(r.pins[4], "100110000")

    @full
    def test_head(self):
        for start, nxt in (("", "110"), ("01", "111"), ("1", "000"), ("11", "100")):
            r = replay("1", "1", start, turns=1, flips=[(0, 0)])
            self.assertEqual(r.packets[1], nxt)


if __name__ == "__main__":
    unittest.main()
