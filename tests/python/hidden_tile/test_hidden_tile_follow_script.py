"""Synchronous hold and autonomous writes on one ordinary Rule 30 run."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, cone
from research.hidden_tile.follow.hidden_tile_follow_register import install as original
from research.hidden_tile.follow.hidden_tile_follow_rest import lean
from research.hidden_tile.follow.hidden_tile_follow_script import (
    WIDTH, decode, install, position, replay, slot,
)


class Script(unittest.TestCase):
    def test_identity_certificates(self):
        source = REPO_ROOT/"Rule30/HiddenFollowPhaseRestCheck.lean"
        self.assertEqual(lean(), source.read_text())

    def test_hold_is_the_original_background(self):
        ref = original(1, 0, 1)
        hold = install(1, 0, 1, "HHH")
        self.assertEqual(hold.data, cone(ref, hold.start, 44))
        self.assertEqual(hold.left[::-1], cone(ref, hold.start-40596, hold.start))

    def test_all_opcode_positions(self):
        for op in "01H":
            row = install(0, 1, 0, op*17)
            for i in range(17):
                self.assertEqual(decode(row, i), op)
                s = slot(op, (16+26*i)%34)
                self.assertEqual(row.data[(16-i)*WIDTH:(17-i)*WIDTH], s)

    def test_independent_installation(self):
        ref = install(0, 1, 0, "1H0")
        for op in "01":
            row = install(0, 1, 0, "1"+op+"0")
            self.assertEqual(row.left, ref.left)
            self.assertEqual(row.data[:WIDTH], ref.data[:WIDTH])
            self.assertNotEqual(row.data[WIDTH:2*WIDTH], ref.data[WIDTH:2*WIDTH])
            self.assertEqual(row.data[2*WIDTH:], ref.data[2*WIDTH:])
        self.assertEqual(position(3), (278965, -95975))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_all_transitions(self):
        for op, c in product("H01", range(2)):
            bit = 1-c if op == "H" else int(op)
            self.assertEqual(replay(1, 0, c, op, extra=2)[2], (1-c, bit, bit, bit))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_ordinary_and_diagnostic(self):
        self.assertEqual(replay(1, 0, 1, "1H0")[2], (0, 1, 1, 0))
        self.assertEqual(replay(1, 0, 1, "1H0", flip=1)[2], (0, 1, 0, 0))


if __name__ == "__main__":
    unittest.main()
