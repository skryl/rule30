import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.radix_commands.double_tape_pent_radix_commands import KEY, PINS, ROTATION, action, replay, routes
from research.double_tape_pent.radix_seven.double_tape_pent_radix_seven import SIX
from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR
from research.general.orbits.orbits import EXE


def commands(bits):
    return tuple(KEY[int(b)] for b in bits)


class CommandTests(unittest.TestCase):
    def test_spacing(self):
        self.assertEqual(tuple(map(len, routes())), (77, 84))
        for j in range(3):
            t, x = PINS[j]
            s, y = PINS[j+4]
            self.assertEqual((PERIOD+t-s, x-y), (64248, 2433))

    def test_validation(self):
        for initial, rules, count, changes in (("10", SIX, 1, []), ("", (), 1, []),
                                               ("", SIX, 0, []), ("1", SIX, 1, [(0, 7)])):
            with self.assertRaises(ValueError):
                replay(initial, rules, count, flips=changes)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class CommandReplayTests(unittest.TestCase):
    def test_rewrite(self):
        for i in range(8):
            bits = f"{i:03b}"
            flips = [(0, 4+j) for j, b in enumerate(bits) if b == "1"]
            r = replay("", ("",), 2, flips=flips, right="10110")
            self.assertEqual(r.commands[1], commands(bits))
            self.assertEqual(r.packets[1:], (bits, bits[1:]+"0"))

    def test_read_edits(self):
        for i in range(8):
            original = f"{i:03b}"
            for j in range(3):
                q = original[j:] + original[:j]
                changed = action(q, 1-int(q[0]))
                result = changed[3-j:] + changed[:3-j]
                r = replay(original.rstrip("0"), ("",), 1, flips=[(0, j)])
                self.assertEqual(r.commands[0][:j+1], commands(original[:j+1]))
                self.assertEqual(r.packets[1], result[1:]+"0")

    def test_rotation(self):
        r = replay("1", ROTATION, 4)
        self.assertEqual(r.packets, ("100", "001", "010", "100", "001"))
        self.assertEqual(r.commands, tuple(commands(w) for w in r.packets[:-1]))
        self.assertEqual(tuple(p[4:] for p in r.pins), r.packets[1:])

    @unittest.skipUnless(os.getenv("RADIX_COMMANDS_FULL") == "1", "set RADIX_COMMANDS_FULL=1")
    def test_every_date(self):
        normal = replay("1", ROTATION, 5, scan=True)
        self.assertEqual(normal.starts, ())
        for k, slot in enumerate((2, 1, 0)):
            early = replay("1", ROTATION, 5, flips=[(k, 4+slot)], scan=True)
            late = replay("1", ROTATION, 5, flips=[(k+1, slot)], scan=True)
            self.assertEqual(early.commands[k+1], commands("000"))
            self.assertEqual(late.commands[k+1], normal.commands[k+1])
            self.assertEqual(early.packets[k+2:], late.packets[k+2:])
            self.assertEqual(early.starts, tuple(PERIOD*j+ANCHOR for j in range(k+1, 5)))
            self.assertEqual(late.starts, early.starts[1:])

    @unittest.skipUnless(os.getenv("RADIX_COMMANDS_FULL") == "1", "set RADIX_COMMANDS_FULL=1")
    def test_six(self):
        r = replay("11", SIX, 8, scan=True)
        self.assertEqual(r.starts, ())
        self.assertEqual(r.packets[3:7], ("100", "011", "110", "111"))
        self.assertEqual(r.commands, tuple(commands(w) for w in r.packets[:-1]))


if __name__ == "__main__":
    unittest.main()
