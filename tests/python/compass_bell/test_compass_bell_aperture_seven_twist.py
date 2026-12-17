import itertools
import unittest

from research.compass_bell.seven_twist.compass_bell_aperture_seven_twist import (
    GLYPHS, TABLE, controller, encode, read_time, replay, source, stream,
)
from research.general.orbits.orbits import EXE


class GeneratedState(unittest.TestCase):
    def test_same_clock(self):
        left = controller(2)
        words = ("00", "01", "10", "11", "IX", "XI", "XX", "II")
        self.assertEqual(len({stream(s) for s in words}), len(words))
        for w in words:
            row = encode(w)
            self.assertEqual(row.data, left+stream(w))
            self.assertEqual(row.start, 1-len(left))
            self.assertEqual(row.right, "011110111010110")

    def test_separate_truth_table_columns(self):
        for g, glyph in GLYPHS.items():
            self.assertEqual("".join(str((glyph >> k) & 1) for k in (21, 27)), TABLE[g])
        self.assertEqual(replay("").states, "0")
        self.assertEqual(replay("X").first, read_time(1)+6)

    @unittest.skipUnless(EXE.is_file(), "full truth table uses the orbit runner")
    def test_all_updates_and_outputs(self):
        for a, op, gate in itertools.product("01", GLYPHS, GLYPHS):
            out = replay(a+op, gate)
            b = TABLE[op][int(a)]
            self.assertEqual(out.states, "0"+a+b)
            trace = a+a+"0"+TABLE[op]+a+b
            self.assertEqual(out.phases, tuple(27+15*int(x) for x in trace))
            self.assertEqual(out.first, read_time(2)+6 if TABLE[gate][int(b)] == "1" else None)

    @unittest.skipUnless(EXE.is_file(), "longer feedback runs use the orbit runner")
    def test_later_state_and_original_source(self):
        for s in ("XIXII", "IXIXX", "01X1X", "XI0IX", "1XXI0"):
            out = replay(s)
            state = "0"
            for g in s:
                state = TABLE[g][int(state)]
            self.assertEqual(out.first is not None, state == "1")
            if set(s) <= {"X", "I"}:
                self.assertEqual(out.first is not None, s.count("X") % 2 == 1)
        a, x = source("X0")
        b, y = source("0X")
        self.assertEqual(a, b)
        self.assertNotEqual(x, y)
        self.assertEqual([v >> 1 for v in x], [v >> 1 for v in y])


if __name__ == "__main__":
    unittest.main()
