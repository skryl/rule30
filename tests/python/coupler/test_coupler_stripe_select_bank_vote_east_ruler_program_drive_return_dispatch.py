from itertools import product
from unittest import TestCase, skipUnless

from research.coupler.stripe_select import coupler_stripe_select_bank_vote_east_ruler_program_drive_return_dispatch as dispatch
from research.general.orbits.orbits import EXE


class DispatchTest(TestCase):
    def test_alternatives(self):
        for a, wait in product(range(2), range(16)):
            codes = {dispatch.decode(a, b, d, wait)
                     for b, d in product(range(2), repeat=2)}
            self.assertEqual(codes, set(range(4)))

    def test_three_independent_pins(self):
        reference = dispatch.paired(36)
        for i, a, b in product(range(2), repeat=3):
            row = dispatch.paired(36+8*i+2*a+b)
            diffs = [j for j in range(-44, 1) if row[j] != reference[j]]
            self.assertEqual(diffs, [j for j, x in zip((-44, -43, -41), (b, a, i)) if x])

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_evolving_machine(self):
        self.assertEqual(dispatch.check_machine()[1:], (32, 9))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_ten_bits(self):
        self.assertEqual(dispatch.check_burst()[1], 1024)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_program(self):
        self.assertEqual(dispatch.check_program([0, 1, 1, 2, 3, 0, 2, 1]*2)[1:], (16, 1032))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_paired_search(self):
        self.assertEqual(dispatch.discover()[1:], (16, 26))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_paired_orbit(self):
        self.assertEqual(dispatch.check_pairs()[1:], (16, 2))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_extended_pair(self):
        result = dispatch.check_tapes([2, 1, 0, 3, 1, 2, 1, 1])
        self.assertEqual(result[1:3], (16, 8))
