"""Check the generated-to-recurrent handoff on unbroken physical cones."""
from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.reel_handoff.double_relay_reel_handoff import (ALIGN, BACK, FRONT, WIRE, board, replay, tail)
from research.double_relay.reel_three.double_relay_reel_three import code, update
from research.forward_loom.carousel.forward_loom_carousel import update as layer_step
from research.hidden_tile.holly.hidden_tile_holly import ENTRY, PHASES, WIDTHS, packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.general.orbits.orbits import EXE, sample
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row


class Handoff(unittest.TestCase):
    def test_all_extensions(self):
        self.assertEqual((len(ALIGN), len(FRONT), len(BACK)), (24, 38, 28))
        for i, y in zip((3, 6, 2, 0, 5), ("000", "011", "101", "110", "111")):
            phase = ENTRY[i]
            width = WIDTHS[phase]
            for extra in range(1 << (17-width)):
                x = WIRE | ((PHASES[phase] + (extra << width)) << 24)
                self.assertEqual(evolve(x, 15) & 2047, code(y))

    def test_permutation_and_return(self):
        suffix = load(ALIGN, tail(13, "python"), "python")
        self.assertEqual(len(suffix), 19*24+24+120)
        for i, east in product((0, 3, 5, 6, 7), ("0", "1", "011")):
            row = Row(suffix+packet(i), -len(suffix), right=east)
            windows = [(327+6*k, -153-4*k, 11) for k in range(13)]
            _, packets = sample(row, windows, "python")
            word = f"{i:03b}"
            for actual in packets:
                self.assertEqual(int(actual[::-1], 2), code(word))
                word = update(word)

    def test_contact(self):
        suffix = load(FRONT+BACK, tail(3, "python"), "python")
        for i in range(8):
            word = f"{i:03b}"
            row = Row(suffix+packet(i), -len(suffix), right="011001")
            at = (13*38, 7-6*38)
            windows = [(at[0], at[1]-2, 3), (13*66+15, -6*66-9, 11)]
            _, (tap, arrived) = sample(row, windows, "python")
            answer = layer_step(word)
            self.assertEqual(tap, "".join(str(int(v) ^ 1) for v in word[1:])+answer)
            self.assertEqual(int(arrived[::-1], 2), code(word[1:]+answer))
            if word[1:] == "11":
                _, (_, changed) = sample(row, windows, "python", flip=at)
                self.assertEqual(int(changed[::-1], 2), code("11"+str(1-int(answer))))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native replay")
    def test_generated_answer_steers_forever_prefix(self):
        ordinary = replay("00101")
        self.assertEqual((ordinary.generated, ordinary.contact, ordinary.answer),
                         ("111", (123799, -57131), "0"))
        direct = replay("00101", result=True)
        self.assertEqual(direct.contact, (123747, -57107))
        self.assertEqual(ordinary.first, (124126, -57291))
        self.assertEqual(ordinary.first, direct.first)
        self.assertEqual(ordinary.strip, ("110",)*6)
        self.assertEqual(direct.strip, ordinary.strip)
        changed = replay("00101", result=True, flip=True)
        self.assertEqual(changed.edits, (direct.contact,))
        self.assertEqual(changed.strip, ("111", "101")*3)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native replay")
    def test_later_window_and_replacements(self):
        for new in map("".join, product("01", repeat=3)):
            h = replay("0011", 0, 5, replace=new)
            self.assertEqual(h.generated, "011")
            self.assertEqual(h.strip[0], new[1:]+layer_step(new))
            self.assertEqual(h.strip[1], update(h.strip[0]))
        self.assertEqual(board("0011", 0, 5, False, "auto").start,
                         board("0011", 0, 5, True, "auto").start)

    def test_limits(self):
        with self.assertRaises(ValueError):
            tail(0, "python")
        with self.assertRaises(ValueError):
            replay("001", 0, flip=True)
        with self.assertRaises(ValueError):
            replay("00", 0)


if __name__ == "__main__":
    unittest.main()
