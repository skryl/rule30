"""Timing arithmetic, launch independence and stationary detector checks."""

from itertools import product
import unittest

from research.general.grid_revisit.grid_revisit_phase_delay import MARKS
from research.general.lamp_stop.octave_lookup import Contact
from research.general.lamp_stop.octave_watch import (
    EXE, PIN, install, last, layout, marker, replay, schedule,
)


def evaluate(sign, ops, edit=None):
    """Count actual high prefixes independently of the timing equations."""
    high = 0
    for k, op in enumerate(ops):
        if op == "N":
            sign ^= 1
        elif op != "H":
            sign = int(op)
        if k == edit:
            sign ^= 1
        high += sign
    return high


class Watch(unittest.TestCase):
    def test_marker(self):
        self.assertEqual(len(marker()), 536)
        self.assertEqual(marker()[:4], "0000")
        self.assertEqual(marker()[-17:], MARKS[1])

    def test_layout(self):
        for n in range(4):
            for ops in map("".join, product("HN01", repeat=n)):
                tape = layout(ops)
                bars = tape.count(".")
                panels = len(tape)-bars
                self.assertEqual(bars*1194+panels*4983, 2388+1153905*n+12354)
                self.assertEqual(13*bars+32*panels, 26+8222*n+90*(2*n+1))

    def test_schedule(self):
        for ops in map("".join, product("HN01", repeat=4)):
            for sign in range(2):
                for k in (None, 0, 1, 2, 3):
                    high = evaluate(sign, ops, k)
                    final = tuple(schedule(sign, ops, k))[-1]
                    self.assertEqual(final, Contact(last(len(ops))-24708*high, 0, int(high > 0)))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_cap(self):
        a = install(0, "")
        b = install(1, "")
        self.assertEqual(a.data[:-305], b.data[:-305])
        self.assertEqual(a.start, -520-4*last(0))
        for sign in (0, 1):
            z = replay(sign, "", scan=True)
            self.assertIsNone(z.first_hit)
            self.assertEqual(z.cap, ("00", "10", "01"))


if __name__ == "__main__":
    unittest.main()
