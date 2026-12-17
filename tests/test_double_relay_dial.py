"""All heads and editable returns measured on the physical Dial column."""
from itertools import product
import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.dial.double_relay_dial import (LABELS, heads, install, instructions, observe,
                               orient, point, reference)
from research.double_relay.port_admission.double_relay_port_admission import rotate
from research.general.orbits.orbits import EXE


class Truth(unittest.TestCase):
    def test_control(self):
        for n in range(4):
            digits = ["".join(z) for z in product("01", repeat=n)]
            for initial, later in product(digits, repeat=2):
                count = 5*(n+14)
                plan = instructions(initial, later, count)
                for z in LABELS[1:]:
                    x, pair = LABELS.index(z), z
                    expected = reference(initial, later, count, z)
                    self.assertEqual(len(expected), count)
                    for i, step in enumerate(plan):
                        p = i % (n+14)
                        self.assertEqual(LABELS[x], orient(pair, p))
                        self.assertEqual(step.emit[x-1], expected[i])
                        x = step.move[x-1]
                        if p == n+13:
                            pair = rotate(pair)
                    self.assertEqual(LABELS[x], rotate(z))

    def test_dates(self):
        for n in range(7):
            k = 4
            self.assertEqual(point(n, "A", k), 4*k*(n+14)+4)
            self.assertEqual(point(n, "B", k), 4*k*(n+14)+5)

    def test_bad_inputs(self):
        for args in [("0", "", 1), ("x", "0", 1), ("0", "0", 0), ("0", "0", -1)]:
            with self.assertRaises(ValueError):
                instructions(*args)
        with self.assertRaises(ValueError):
            point(3, "C")
        with self.assertRaises(ValueError):
            install("0", "1", 1, "010")


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_pair(self):
        part = install("1", "0", 15)
        dates = [19201+19698*i for i in range(15)]
        for edit, z, expected in ((None, "11", "101011111000101"),
                                  (4, "01", "101011011001010"),
                                  (5, "10", "101011101010000")):
            hits = observe(part, edit=edit)
            self.assertEqual([t for t, x, b in hits], dates)
            self.assertEqual(heads(hits), expected)
            i = edit or 0
            self.assertEqual(expected[:i], reference("1", "0", 15, "11")[:i])
            self.assertEqual(expected[i:], reference("1", "0", 15, z)[i:])
            self.assertEqual(expected[6:8], z)
            self.assertEqual([LABELS[x] for t, x, b in hits],
                             [orient("11" if j < i else z, j) for j in range(15)])

    @unittest.skipUnless(os.getenv("DIAL_FULL") == "1", "set DIAL_FULL=1 for multiple full rounds")
    def test_reset(self):
        part = install("01", "10", 32, "00")
        hits = observe(part)
        self.assertEqual(heads(hits), reference("01", "10", 32, "00"))
        self.assertEqual(heads(hits)[4:6], "01")
        self.assertEqual(heads(hits)[20:22], "10")
        self.assertEqual([t for t, x, b in hits], [19201+19698*i for i in range(32)])


if __name__ == "__main__":
    unittest.main()
