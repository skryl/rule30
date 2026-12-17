"""Continuous scans across independent reloads at a single site."""

import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.birch.hidden_tile_birch import PERIOD, install, replay
from research.general.orbits.orbits import EXE


class Birch(unittest.TestCase):
    def test_no_jobs(self):
        self.assertEqual(replay("").reports, ())
        with self.assertRaises(ValueError):
            replay("2")
        with self.assertRaises(ValueError):
            replay("0", extra=-1)

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin")
    def test_every_job_and_reset(self):
        r = replay("01111000")
        self.assertEqual((r.width, r.stages, r.through), (427387, 4, 105712))
        self.assertEqual(PERIOD, 26411)
        expected = (4710, *range(26686, 30509, 14), *range(30757, 31122, 14),
                    *range(53097, 56920, 14))
        self.assertEqual(r.reports, expected)
        self.assertEqual(len(r.reports), 576)
        self.assertEqual(install("1"), install("10"))

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build native runners")
    def test_middle_job(self):
        a = replay("101001", backend="scalar")
        b = replay("100101")
        for contact, tick, site, control in [
            ("first", 26411, 77, b), ("writer", 26413, 71, a), ("child", 27197, 849, a)
        ]:
            with self.subTest(contact=contact):
                r = replay("101101", change=(1, contact))
                self.assertEqual(r.flip, (tick, site))
                self.assertEqual(r.reports, control.reports)
                self.assertEqual(r.reports[-1], 57532)
        with self.assertRaises(ValueError):
            replay("10", change=(0, "child"))
