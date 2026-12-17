import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.radix_three.double_tape_pent_radix_three import CHECK, REPEAT, compile_turn, replay, route
from research.hidden_tile.holly.hidden_tile_holly import ENTRY
from research.hidden_tile.holly_home.hidden_tile_holly_home import ARRIVE, PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR
from research.hidden_tile.holly_toggle.hidden_tile_holly_toggle import IN, OUT
from research.general.orbits.orbits import EXE


ACT = (
    (1, 2, 3, 4, 5, 6, 7, 8, 0),
    (8, 0, 5, 1, 6, 7, 4, 2, 7),
    (1, 6, 5, 4, 0, 5, 7, 3, 8),
)


class ThreeTest(unittest.TestCase):
    def test_all_keys(self):
        for first in (True, False):
            for mask in range(256):
                steps = route(mask, first)
                for i in range(8):
                    j = ARRIVE[i ^ 4] if first else OUT[i // 2][i % 2]
                    s = ENTRY[j]
                    for d in steps:
                        s = ACT[d][s]
                    self.assertEqual(s, ENTRY[IN[i % 4][mask >> i & 1]])

    def test_coordinates(self):
        for masks in (REPEAT, CHECK, (0, 1, 255)):
            turn = compile_turn(masks)
            self.assertEqual(len(turn.commands), 799)
            self.assertEqual(tuple((t, x) for t, x, _ in turn.contacts),
                             ((61839, 3560), (64413, 2372), (66987, 1184)))

    def test_errors(self):
        for bad in [(), (1, 2), (0, 1, 256), (-1, 1, 1)]:
            with self.assertRaises(ValueError):
                compile_turn(bad)
        for bits, program, flips in [("01", [REPEAT], []), ("111", [], []),
                                     ("101", [CHECK], [(0, 3)])]:
            with self.assertRaises(ValueError):
                replay(bits, program, flips=flips)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class ThreeReplayTest(unittest.TestCase):
    def test_all_edits(self):
        for triple in range(8):
            bits = f"{triple:03b}"
            edits = [(0, j) for j in range(3) if "101"[j] != bits[j]]
            r = replay("101", [REPEAT]*2, flips=edits, right="0011101")
            self.assertEqual(r.packets, ("101", bits, bits))
            self.assertEqual(r.pins, ("101", bits))

    def test_cascade(self):
        r = replay("111", [CHECK]*3, scan=True)
        self.assertEqual(r.packets, ("111",)*4)
        self.assertEqual(r.starts, ())
        for j in range(3):
            r = replay("111", [CHECK]*3, flips=[(0, j)], scan=True)
            self.assertEqual(r.pins[0], "111"[:j+1] + "000"[j+1:])
            self.assertEqual(r.packets[1:], ("111"[:j] + "000"[j:], "000", "000"))
            self.assertEqual(r.starts, tuple(ANCHOR + k*PERIOD for k in range(1+(j > 0), 3)))

    def test_nonlinear_program(self):
        stages = ((0x3c, 0x69, 0x80), (0x17, 0x81, 0xfa), REPEAT)
        edits = [(1, 1), (2, 0), (2, 2), (2, 2)]
        r = replay("110", stages, flips=edits, scan=True)
        self.assertEqual(r.packets[-1][1:], r.packets[-2][1:])
        self.assertNotEqual(r.packets[-1][0], r.packets[-2][0])


if __name__ == "__main__":
    unittest.main()
