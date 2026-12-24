import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank import (
    Combine, PROGRAM, Put, replay, seed,
)
from research.general.orbits.orbits import EXE


class SelectBankTests(unittest.TestCase):
    def test_replay(self):
        offsets = ((0, 2, 4, 10), (0, 6, 8, 14))
        for a in (0, 1):
            x, y = (seed(PROGRAM, (a,), b) for b in (0, 1))
            self.assertEqual(x.start, y.start)
            self.assertEqual(x.data[:-2], y.data[:-2])
            self.assertEqual((x.data[-2:], y.data[-2:]), ("01", "11"))
            for b in (0, 1):
                _, t, final, choice, flags, events = replay(PROGRAM, (a,), b, "python")
                self.assertEqual((t, final, choice), (392, b, b ^ (1-a)))
                self.assertEqual(flags[:4], offsets[a])
                self.assertEqual(events[1], choice)

    def test_empty_and_constant(self):
        program = (Combine(Put(0, 0), 0),)
        for b in (0, 1):
            self.assertEqual(replay((), (), b, "python")[2:4], (b, 1-b))
            self.assertEqual(replay(program, (0,), b, "python")[2:4], (0, 1))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the three-tap example")
    def test_arbitrary_inputs(self):
        readings = []
        for a, c in product(range(2), repeat=2):
            cases = [replay(PROGRAM, (a, c), b) for b in (0, 1)]
            self.assertEqual(cases[0][4], cases[1][4])
            for b, (_, t, final, choice, _, events) in enumerate(cases):
                self.assertEqual((t, final, choice), (399, b, b ^ (a & (1-c))))
                readings.append(events)
        for k in range(65):
            # Any aligned window of 2P+2 timed visits identifies all three bits.
            self.assertEqual(len({v[k:k+34] for v in readings}), 8)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay((), (1, 0, 0), 0)
        with self.assertRaises(ValueError):
            replay((), (), 2)
