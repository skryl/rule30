"""Physical tests of both phases of the oscillator wake."""

from unittest import TestCase, skipUnless

from research.general.grid_revisit import grid_revisit_majority_scan_stripe as stripe
from research.general.orbits.orbits import EXE


class StripeTest(TestCase):
    def test_domain(self):
        for n in (0, -1, 128):
            with self.assertRaises(ValueError):
                stripe.measure(None, n, 'auto')

    @skipUnless(EXE.is_file(), 'build orbit_fast')
    def test_delays(self):
        records = stripe.replay()
        self.assertEqual(len(records), 13)
        for n, _, preceding, release, p, window, delay in records:
            self.assertEqual(release, 1542+360*7+384*127+48*n+preceding+1)
            self.assertEqual(p, release-(2223+534*7+608*127)-10-2*(preceding+1))
            if preceding < 4:
                self.assertEqual(delay, 6)
            else:
                self.assertEqual(delay, 13)
                if preceding % 2:
                    self.assertEqual(window[3:5], '00')
                else:
                    self.assertEqual(window[2:4], '11')
