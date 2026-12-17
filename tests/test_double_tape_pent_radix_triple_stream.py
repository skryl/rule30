import os
import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.radix_triple_stream.double_tape_pent_radix_triple_stream import AND, XNOR, controls, replay, source
from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR
from research.general.orbits.orbits import EXE


full = unittest.skipUnless(os.getenv("RADIX_STREAM_FULL") == "1", "set RADIX_STREAM_FULL=1")


def alarms(start, turns):
    return tuple(ANCHOR+PERIOD*k for k in range(start, turns))


class ScheduleTests(unittest.TestCase):
    def test_independent(self):
        for mask in range(16):
            body = controls((mask, 0, 0))
            self.assertEqual(len(body), 551)
            for d in product((0, 1), repeat=2):
                other = controls((mask, *d))
                self.assertEqual([(i, a ^ b) for i, (a, b) in enumerate(zip(body, other)) if a != b],
                                 [(73+157*k, 1 << 14) for k, bit in enumerate(d) if bit])

    def test_appendants(self):
        self.assertEqual(source("0011", "0101", AND)[::3], ("", "01", "1", "111"))
        self.assertEqual(source("0011", "0101", XNOR)[::3], ("001", "01", "1", "111"))

    def test_validation(self):
        for x, y, mask, n, edits in (("", "", 8, 1, ()), ("1", "", 9, 1, ()), ("2", "0", 0, 1, ()),
                                     ("1", "0", 16, 1, ()), ("1", "1", 8, 0, ()),
                                     ("0", "0", 9, 5, ((0, 7),)), ("1", "1", 9, 2, ((1, 5),))):
            with self.assertRaises(ValueError):
                replay(x, y, mask, turns=n, flips=edits)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class OrbitTests(unittest.TestCase):
    def test_both_masks(self):
        for table in (AND, XNOR):
            for a, b in product((0, 1), repeat=2):
                r = replay(str(a), str(b), table, turns=1, right="010111")
                ans = a & b if table == AND else int(a == b)
                self.assertEqual(r.packets, ("100", f"{a}{b}{ans}"))
                self.assertEqual(r.pins, (f"100{a}{a}{b}{b}0{ans}",))

    def test_blocked(self):
        r = replay("11", "01", turns=4)
        self.assertEqual(r.packets, ("100", "100", "000", "000", "000"))
        self.assertEqual(r.pins[3], "000101000")

    @full
    def test_all_masks(self):
        for table in range(16):
            for a, b in product((0, 1), repeat=2):
                r = replay(str(a), str(b), table, turns=1)
                self.assertEqual(r.packets[1], f"{a}{b}{(table >> (2*a+b)) & 1}")

    @full
    def test_causal(self):
        for pin, start in ((8, 1), (4, 2), (6, 3), (3, 2), (5, 3), (0, 1)):
            r = replay("01", "01", turns=4, scan=True, flips=[(0, pin)])
            self.assertEqual(r.starts, alarms(start, 4))
            self.assertEqual(r.packets[4], "000")
            self.assertEqual(r.pins[3], "000101000")

    @full
    def test_compare(self):
        for x, y, start in (("01", "00", 5), ("10", "11", 6), ("01", "01", 8)):
            r = replay(x, y, scan=True)
            self.assertEqual(r.starts, alarms(start, 7))
            self.assertEqual(r.pins[0][-1], r.pins[3][0])
            self.assertEqual(r.pins[3][-1], r.pins[6][0])

    @full
    def test_arbitrary(self):
        for x, y, start in (("10", "10", 4), ("11", "10", 5), ("10", "11", 6)):
            r = replay(x, y, AND, scan=True)
            self.assertEqual(r.starts, alarms(start, 7))
            self.assertEqual(r.pins[6], "000101000")


if __name__ == "__main__":
    unittest.main()
