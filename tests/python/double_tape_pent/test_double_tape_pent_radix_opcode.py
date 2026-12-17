import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.radix_opcode.double_tape_pent_radix_opcode import KEY, PINS, SIX, action, replay
from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR
from research.general.orbits.orbits import EXE


class OpcodeTests(unittest.TestCase):
    def test_command_difference(self):
        self.assertEqual(KEY[0] ^ KEY[1], 1 << 18)
        self.assertEqual(PINS[0], (60489, 4175))
        for i in range(8):
            bits = f"{i:03b}"
            self.assertEqual(action(bits, int(bits[0])), bits)
            if bits[2] == "0":
                for b in (0, 1):
                    self.assertEqual(action(bits, b), str(b)+bits[1:])

    def test_errors(self):
        for word, rules, turns, flips in (("110", SIX, 1, ()), ("1", (), 1, ()),
                                          ("", SIX, 2, [(0, -1)]), ("", SIX, 0, ())):
            with self.assertRaises(ValueError):
                replay(word, rules, turns, flips=flips)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class OpcodeReplayTests(unittest.TestCase):
    def test_either_instruction(self):
        for i in range(8):
            bits = f"{i:03b}"
            for flip in (False, True):
                value = int(bits[0]) ^ flip
                r = replay(bits.rstrip("0"), ("",), 1, right="001010", flips=[(0, 0)] if flip else [])
                self.assertEqual(r.commands, (KEY[i // 4],))
                self.assertEqual(r.packets[1], action(bits, value)[1:]+"0")

    def test_single_program(self):
        for word, expected in (("1", (1, 0, 0)), ("01", (0, 1, 0)),
                               ("001", (0, 0, 1)), ("", (0, 0, 0))):
            r = replay(word, SIX, 3)
            self.assertEqual(r.commands, tuple(KEY[b] for b in expected))

    def test_live_selection(self):
        for j in range(8):
            flips = [(0, k+4) for k, b in enumerate(f"{j:03b}") if b == "1"]
            r = replay("", ("",), 2, flips=flips)
            self.assertEqual(r.packets[1], f"{j:03b}")
            self.assertEqual(r.commands[1], KEY[j // 4])
            self.assertEqual(r.pins[1][:3], f"{j:03b}")

    @unittest.skipUnless(os.getenv("RADIX_OPCODE_FULL") == "1", "set RADIX_OPCODE_FULL=1 for Six")
    def test_two_scans(self):
        normal = replay("11", SIX, 8, scan=True)
        early = replay("11", SIX, 8, flips=[(4, 4)], scan=True)
        late = replay("11", SIX, 8, flips=[(5, 0)], scan=True)
        self.assertEqual(normal.packets[3:7], ("100", "011", "110", "111"))
        self.assertEqual(normal.commands[3:7], (KEY[1], KEY[0], KEY[1], KEY[1]))
        self.assertEqual(normal.starts, ())
        self.assertEqual(early.commands[5], KEY[0])
        self.assertEqual(late.commands[5], KEY[1])
        self.assertEqual(early.packets[5:], ("010", "100", "000", "000"))
        self.assertEqual(late.packets[5:], ("110", "100", "000", "000"))
        self.assertEqual(early.starts, (PERIOD*7+ANCHOR,))
        self.assertEqual(late.starts, early.starts)


if __name__ == "__main__":
    unittest.main()
