import io
import unittest
from contextlib import redirect_stdout
from itertools import product

from research import REPO_ROOT
from research.coupler.stripe_switch.coupler_stripe_switch import (
    BASE, PINS, entries, inspect, priority, switch,
)
from research.coupler.stripe_switch.coupler_stripe_switch_table import lean, template
from research.general.orbits.orbits import EXE


class SwitchTests(unittest.TestCase):
    def test_certificates(self):
        data = io.StringIO()
        with redirect_stdout(data):
            lean()
        src = REPO_ROOT / "Rule30" / "CouplerStripeSwitchTable.lean"
        self.assertEqual(src.read_text(), data.getvalue())
        words = template()
        self.assertEqual(len(words), 980)
        for t in range(7):
            for j in range(980):
                x, y, z = (words[k] >> t & 1 for k in (j-2, j-1, j))
                self.assertEqual(words[j] >> ((t+1) % 7) & 1, x ^ (y | z))

    def test_pin_positions(self):
        blank = entries([], [])
        self.assertEqual("".join(str(blank[i]) for i in range(-980, 980)), BASE*2)
        for bits in product((0, 1), repeat=6):
            row = switch(bits)
            self.assertEqual(tuple(row[i] for i in PINS), bits)
            self.assertTrue(all(row[j] == blank[j] for j in range(-1100, 50)
                                if j not in PINS))
        x, y = entries([], [5]), entries([0], [5])
        self.assertEqual([j for j in range(-1000, 6200) if x[j] != y[j]], [0])

    def test_scalar(self):
        for bits in ((0, 0, 1, 1, 1, 1), (0, 0, 1, 0, 1, 0),
                     (0, 1, 0, 1, 1, 1), (1, 1, 0, 0, 1, 0)):
            reference = inspect(bits, "python")[1:]
            self.assertEqual(reference, inspect(bits, tail="111010101010001"*20)[1:])
        self.assertEqual(priority([0], [0], "python")[1:], (57, 1953, 1))
        self.assertEqual(priority([], [], "python")[1:], (None, None, None))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for all 64 input rows")
    def test_all_six_bits(self):
        found = set()
        for bits in product((0, 1), repeat=6):
            _, k, j, value = inspect(bits)
            found.add((k, j, value))
        self.assertEqual(found, {(16, 140, 0), (16, 237, 1), (49, 57, 1), (49, 93, 0)})

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for longer stationary runs")
    def test_distant(self):
        for k, l in ((0, 2), (5, 4), (3, 3)):
            _, first, date, bit = priority([k], [l])
            self.assertEqual(bit, int(k <= l))
            self.assertEqual(first, 980*min(k, l)+(57 if bit else 237))
            self.assertEqual(date, 980*min(k, l)+(1953 if bit else 2081))
        self.assertEqual(priority([1, 4], [1, 5])[1:], (1037, 2933, 1))
        self.assertEqual(priority([], [5])[1:], (5137, 6981, 0))
        self.assertEqual(priority([0], [5])[1:], (57, 1953, 1))
