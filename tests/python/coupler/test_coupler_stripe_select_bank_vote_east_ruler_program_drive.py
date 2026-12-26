import unittest

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive import (
    check_drive, check_dual, drive, dual,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive_loop import (
    loop_table, octet_table, replay, search,
)
from research.general.orbits.orbits import EXE


class DriveTests(unittest.TestCase):
    def test_literal_inputs(self):
        for c in range(2):
            self.assertEqual(drive(0, 0, 0, c) ^ drive(1, 0, 0, c), 64)
            for d in range(2):
                self.assertEqual(dual(0, 0, c, d) ^ dual(0, 0, c, 1-d), 1)
                self.assertEqual(dual(0, 0, c, d) ^ dual(0, 0, 1-c, d), 2)

    def test_recurring_controls(self):
        check_drive("python", 16)
        _, commands = check_dual("python", 16)
        self.assertEqual(commands, 16)

    def test_regenerate(self):
        table = loop_table()
        self.assertEqual(table, search())
        self.assertEqual(max(table).bit_length(), 29)
        self.assertEqual(len(set(table)), 4096)
        octets = octet_table()
        self.assertEqual(len(set(octets)), 256)
        self.assertEqual(max(octets).bit_length(), 26)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for all instruction replays")
    def test_replay(self):
        replay(loop_table(), 16, 8, "auto")
        replay(octet_table(), 6, 8, "auto")
