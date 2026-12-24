import unittest

from research.coupler.stripe_select.coupler_stripe_select_rearm import (
    background, replay, seed,
)
from research.general.orbits.orbits import EXE


PROGRAM = [(1, 0, 1), (0, 1, 0), (1, 0, 1)]


class SelectRearmTests(unittest.TestCase):
    def test_fixed_field(self):
        for mode in (0, 1):
            t, x = seed(PROGRAM, mode, 0)
            _, y = seed(PROGRAM, mode, 1)
            self.assertEqual((t, x.start), (576, -128-15*t))
            self.assertEqual(x.data[:-2], y.data[:-2])
            self.assertEqual((x.data[-2:], y.data[-2:]), ("01", "11"))
            self.assertEqual(x.left, y.left)
            self.assertEqual(x.left[::-1], background(mode, x.start-36, x.start))
            self.assertEqual(x.right, "0")
        self.assertEqual(background(0, -72, 72), background(1, -74, 70))

    def test_first_and_later_reports(self):
        for b in (0, 1):
            _, t, commands = replay(PROGRAM, 0, b, 8, "python")
            self.assertEqual((t, commands), (576, (1-b,)*9))

    def test_empty_program(self):
        for b in (0, 1):
            _, t, commands = replay([], 1, b, 15, "python")
            self.assertEqual((t, commands), (576, (b, 1-b)*8))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the long example")
    def test_next_phase(self):
        for b in (0, 1):
            _, t, commands = replay(PROGRAM*3, 1, b, 2047)
            self.assertEqual(t, 1152)
            self.assertEqual(commands, (1-b, b)*1024)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay([], 2, 0)
        with self.assertRaises(ValueError):
            replay([], 0, 1, repeats=0)
