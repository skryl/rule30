from itertools import product
from unittest import TestCase, skipUnless

from branch import INVERSE_EXE
from hidden_tile_holly import ENTRY, PHASES, WIDTHS
from moving_reel import rule
from moving_reel_contact import KEY, RECODE, replay, triple
from orbits import EXE
from recurrent import _evolve


class MovingReelContact(TestCase):
    def test_outlet(self):
        for b, c, d, e, f in product(range(2), repeat=5):
            g = rule(b, c, d)
            h = rule(c, d, e)
            phase = c ^ e
            if not g:
                self.assertEqual(h, phase)
            i = (ENTRY[RECODE[phase][4*f+2*g+h]]+2) % 9
            for ext in range(1 << (12-WIDTHS[i])):
                y = KEY[phase] | (PHASES[i] << 25) | (ext << (25+WIDTHS[i]))
                self.assertEqual(_evolve(y, 15) & 127, int(triple(f, g, h)[::-1], 2))

    def test_complete_replacement(self):
        for values in product(range(2), repeat=3):
            for ext in range(4):
                x = int(triple(*values)[::-1], 2) | (ext << 7)
                self.assertEqual(_evolve(x, 4) & 1, rule(*values))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_native(self):
        self.assertEqual(replay("00010")[1:], ("011", 1))
        self.assertEqual(replay("00010", flip_first=True)[1:], ("111", 0))
        for i in range(8):
            self.assertEqual(replay("00010", assign=f"{i:03b}")[2], 110 >> i & 1)
