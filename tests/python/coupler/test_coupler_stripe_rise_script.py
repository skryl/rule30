"""Clock arithmetic and sampled writes of the far command reader."""

from itertools import product
import unittest

from research.coupler.stripe_select import coupler_stripe_rise_script as script
from research.general.orbits.orbits import EXE


class Script(unittest.TestCase):
    def test_all_orders(self):
        for length in range(9):
            for bits in product("01", repeat=length):
                word = "".join(bits)
                phase = script.phase(word)
                s = 1
                for m in range(3*length+3):
                    a, b = phase+s, phase+s+(19 << m)
                    left = (a & -a).bit_length()-1
                    right = (b & -b).bit_length()-1
                    self.assertEqual(min(left, right), m)
                    self.assertLessEqual(left, m+2)
                    if m % 3 == 0:
                        up = (word+"0")[m//3] == "1"
                        expected = (m+2, m) if up else (m, m+2)
                        self.assertEqual((left, right), expected)
                    s += (40 if left > right else 41) << m
                self.assertEqual(phase+s, 41 << (3*length+3))

    def test_gap(self):
        self.assertEqual(script.boundary([15, 18, 19, 22], 0), (0, 16))
        self.assertEqual(script.boundary([15, 18, 19, 22], 1), (2, 20))
        with self.assertRaises(AssertionError):
            script.boundary([10, 11, 12], 0)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            script.phase("01f")

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_both_orders(self):
        slots = []
        for word in ("0", "1"):
            row = script.compile_row(word, "auto")
            _, [entry] = script.observe(row, 1, "auto")
            slots.append((entry.first.data, entry.second.data))
        self.assertEqual(slots, [(17, 21), (21, 17)])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_cut_and_continue(self):
        _, d, base = script.verify("", mode="continue")
        _, e, swapped = script.verify("")
        _, f, trimmed = script.verify("", mode="trim")
        self.assertEqual((d, e, f), (16, 16, 16))
        self.assertEqual([r.result for r in base], ["second", "second"])
        for trace in (swapped, trimmed):
            self.assertEqual([r.result for r in trace], ["second", "tie"])
            self.assertEqual(trace[-1].first.marker, d)
