"""Finite checks of repeated sender windows and phase arithmetic."""
from unittest import TestCase, skipUnless

from research.coupler.overview.coupler import install
from research.general.orbits.orbits import EXE, sample


class TestCopperSeries(TestCase):
    def test_all_phases(self):
        for m in range(60):
            step = 1 << m
            phases = {(-40 * step * n) % 533 for n in range(533)}
            self.assertEqual(len(phases), 533)

    @skipUnless(EXE.is_file(), "the physical replay needs the native runner")
    def test_partial_recurrence(self):
        # This is a compact Coupler, with the 31st cell followed by zeros.
        # The Queue theorem uses a larger sufficient period.
        for bit in (0, 1):
            row = install(0, bit)
            for t, west in ((16384, 1-bit), (32768, 5-3*bit)):
                queries = [(s, s-west-1, west+33) for s in (0, t)]
                _, (start, copy) = sample(row, queries)
                self.assertEqual(copy[1:], start[1:])
                self.assertNotEqual(copy[0], start[0])
