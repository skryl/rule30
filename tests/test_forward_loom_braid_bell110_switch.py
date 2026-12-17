import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.bell110_switch.forward_loom_braid_bell110_switch import (
    board, check_strip, compile_map, library, replay, step,
)
from research.general.orbits.orbits import EXE


class Library(unittest.TestCase):
    def test_all_maps(self):
        self.assertEqual(len(library()), 64)
        for table in library():
            code = compile_map(table)
            self.assertEqual(len(code), 5)
            images = "ABC!"
            for q in code:
                images = "".join(step(q, s) for s in images)
            self.assertEqual(images, table+"!")
        with self.assertRaises(ValueError):
            compile_map("BCD")


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_strip(self):
        check_strip()

    def test_same_controls(self):
        a, c = board("r!.", "A"), board("r!.", "C")
        self.assertEqual((a.start, a.data[:-9]), (c.start, c.data[:-9]))
        quiet = replay("r!.", "A", right="101")
        self.assertEqual((quiet.states, quiet.marks), ("ABBB", ()))
        active = replay("r!.", "C", east="01101", right="110")
        self.assertEqual((active.states, active.marks), ("CA!!", (141193, 211129)))
        self.assertEqual(active.stop_pulses, (139855,))
        self.assertEqual(active.gate_bytes[1], 180)
        suppressed = replay("r!.", "C", cancel=1)
        self.assertEqual((suppressed.states, suppressed.marks), ("CAAA", ()))

    def test_merge_flip(self):
        result = replay("xm!", "C")
        self.assertEqual(result.states, "CBCC")
        self.assertEqual(result.marks, ())


if __name__ == "__main__":
    unittest.main()
