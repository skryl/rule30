import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.radix_seven.double_tape_pent_radix_seven import SIX, PINS, codes, compile_turn, padded, replay
from research.hidden_tile.holly.hidden_tile_holly import ENTRY
from research.hidden_tile.holly_home.hidden_tile_holly_home import ARRIVE, PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import IN, OUT
from research.general.orbits.orbits import EXE


def act(steps, phase):
    for d in steps:
        phase = ((1, 2, 3, 4, 5, 6, 7, 8, 0),
                 (8, 0, 5, 1, 6, 7, 4, 2, 7),
                 (1, 6, 5, 4, 0, 5, 7, 3, 8))[d][phase]
    return phase


class SevenTest(unittest.TestCase):
    def test_all_phases_and_appendants(self):
        enter, carry, clear, seal, choices = codes()
        for i in range(8):
            outlet = ENTRY[OUT[i // 2][i % 2]]
            read = ENTRY[IN[i % 4][i // 4]]
            self.assertEqual(act(enter, ENTRY[ARRIVE[i ^ 4]]), read)
            self.assertEqual(act(carry, outlet), read)
            self.assertEqual(act(clear, outlet), ENTRY[IN[i % 4][0]])
            self.assertEqual(act(seal, outlet), ENTRY[i ^ 4])
            for m in range(8):
                app = f"{m:03b}".rstrip("0")
                self.assertEqual(len(compile_turn(app)), 799)
                residual = f"{i:03b}"[:2].rstrip("0")
                value = int(padded(residual + (app if i % 2 else "")), 2)
                self.assertEqual(act(choices[m ^ 4], outlet), ENTRY[IN[value % 4][value // 4]])

    def test_coordinates(self):
        self.assertEqual(PINS, ((60474, 4190), (61800, 3578), (63126, 2966),
                                (64452, 2354), (65778, 1742), (67104, 1130), (68430, 518)))

    def test_errors(self):
        for w, rules, turns, flips in (("0", SIX, 1, ()), ("", ("2",), 1, ()),
                                       ("", (), 1, ()), ("111", SIX, 0, ()),
                                       ("", SIX, 2, [(0, 7)])):
            with self.assertRaises(ValueError):
                replay(w, rules, turns, flips=flips)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class SevenReplayTest(unittest.TestCase):
    def test_every_contact(self):
        for j in range(7):
            r = replay("1", ["011", ""], 2, right="001101", flips=[(0, j)], strict=False)
            self.assertEqual(r.pins[0][:3], "100")
            self.assertEqual(r.packets[1], r.pins[1][:3])
            if j in (0, 3):
                self.assertEqual(r.packets[1], "000")
            if j >= 4:
                self.assertEqual(r.packets[1], f"{3 ^ (1 << (6-j)):03b}")

    def test_one_veto(self):
        r = replay("1", ["011", ""], 2, flips=[(0, 3)], scan=True)
        self.assertEqual(r.packets, ("100", "000", "000"))
        self.assertEqual(r.starts, (PERIOD + ANCHOR,))

    @unittest.skipUnless(os.getenv("RADIX_SEVEN_FULL") == "1", "set RADIX_SEVEN_FULL=1 for Six")
    def test_six(self):
        normal = replay("11", SIX, 8, scan=True)
        self.assertEqual(normal.starts, ())
        self.assertEqual(normal.pins[3], "1001011")
        self.assertEqual(normal.pins[4][:3], "011")
        early = replay("11", SIX, 8, flips=[(3, 5)], scan=True)
        late = replay("11", SIX, 8, flips=[(4, 1)], scan=True)
        cancel = replay("11", SIX, 8, flips=[(3, 3)], scan=True)
        self.assertEqual(early.packets[4:], ("001", "010", "100", "000", "000"))
        self.assertEqual(late.packets[4], "011")
        self.assertEqual(late.packets[5:], early.packets[5:])
        self.assertEqual(early.starts, (PERIOD*7+ANCHOR,))
        self.assertEqual(late.starts, early.starts)
        self.assertEqual(cancel.starts, tuple(PERIOD*i+ANCHOR for i in range(4, 8)))


if __name__ == "__main__":
    unittest.main()
