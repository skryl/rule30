"""Signed counter arithmetic, record isolation and fixed alarm checks."""

from itertools import product
import unittest

from research.general.grid_revisit.grid_revisit_phase_delay import MARKS
from research.general.lamp_stop.octave_meter import (
    EXE, PIN, capacity, date, install, layout, marker, origin, replay, schedule,
)


def evaluate(x, script, flip):
    bit = 1
    for k, op in enumerate(script):
        if op in "Nn":
            bit ^= 1
        elif op in "0-1+":
            bit = int(op in "1+")
        if k == flip:
            bit ^= 1
        if op in "01HN":
            x += 1 if bit else -1
    return bit, x


class Meter(unittest.TestCase):
    def test_marker(self):
        self.assertEqual(len(marker()), 536)
        self.assertEqual(marker()[-17:], MARKS[0])
        self.assertEqual(marker()[:2], "00")

    def test_layout(self):
        for n in range(4):
            for script in map("".join, product("HN01hn+-", repeat=n)):
                B = 3
                tape = layout(B, script)
                bars = tape.count(".")
                panels = len(tape)-bars
                self.assertEqual(bars*1194+panels*4983+1194, origin(n)+519+date(B, n)+414)
                self.assertEqual(13*bars+32*panels, 8132*n+32+130*(B+n)+90)

    def test_schedule(self):
        for script in map("".join, product("HN01hn+-", repeat=3)):
            for q, w, x in [("01", "00", 0), ("01", "11", 1), ("10", "00", 2), ("11", "11", 3)]:
                for k in (None, 0, 1, 2):
                    bit, signed = evaluate(x, script, k)
                    p = tuple(schedule(q, w, script, k))[-1]
                    self.assertEqual((p.sign, p.count), (bit, signed))
                    self.assertEqual(p.tick+3060*signed, 1242+3060*3+837142*3)
                    self.assertEqual(p.site+3060*signed, origin(3)+567+3060*3-279701*3)
        self.assertEqual(tuple(schedule("00", "11", "1H")), ())

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_cap(self):
        a, b = install("1", "0", ""), install("1", "1", "")
        changed = [a.start+k for k, (x, y) in enumerate(zip(a.data, b.data)) if x != y]
        self.assertEqual(changed, [origin(0)+945])
        self.assertEqual(a.start, -520-4*(date(capacity(1), 0)+414))
        for q, w, first in [("1", "0", None), ("1", "1", 13864), ("0", "1", None),
                            ("01", "10", None), ("10", "01", 25804)]:
            result = replay(q, w, "", scan=True)
            self.assertEqual(result.first_hit, first)
            self.assertEqual(result.guard, None if first else "01")


if __name__ == "__main__":
    unittest.main()
