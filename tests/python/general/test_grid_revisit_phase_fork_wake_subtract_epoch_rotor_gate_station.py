"""Fixed reports, normal arithmetic and the one-cell erasure diagnostic."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_epoch_rotor_gate_station as station
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.restart.hidden_tile_restart import PIN


@unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs hidden_tile_pin and orbit_fast")
class RotorStation(unittest.TestCase):
    def test_one_bit_and_common_tails(self):
        for mode, slot in (("borrow", 8), ("enable", 1)):
            for laps in (0, 1):
                t = station.date(mode, laps)
                a, b = (station.install(mode, bit, laps) for bit in (0, 1))
                self.assertEqual((a.start, a.left, a.right), (b.start, b.left, b.right))
                self.assertEqual((a.start, a.left, len(a.right)), (-4*t, "01", 4182))
                diff = [a.start+i for i, (u, v) in enumerate(zip(a.data, b.data, strict=True))
                        if u != v]
                self.assertEqual(diff, [1-t+slot])
                self.assertEqual((a[diff[0]], b[diff[0]]), (0, 1))

    def test_running_borrow(self):
        for laps in (0, 1, 3):
            for b in (0, 1):
                result = station.replay("borrow", b, laps, extra=4352)
                self.assertEqual(result.date, 1239+4352*laps)
                self.assertEqual((result.at_turn, result.flag, result.following_high), (1-b, b, b))
                self.assertEqual(result.hits, (result.date,) if b else ())
            muted = station.replay("borrow", 1, laps, flip=True)
            self.assertEqual((muted.flag, muted.following_high), (1, 0))
            self.assertNotIn(muted.date, muted.hits)

    def test_enable_both_directions(self):
        for laps in (0, 1):
            for b in (0, 1):
                for edit in (False, True):
                    result = station.replay("enable", b, laps, flip=edit)
                    self.assertEqual(result.date, 2327+4352*laps)
                    self.assertEqual(result.flag, b)
                    self.assertEqual(result.following_high, b ^ edit)
                    self.assertEqual(result.hits, (result.date,) if b ^ edit else ())

    def test_silent_continuation(self):
        baseline = station.install("enable", 0)
        _, (quiet,) = sample(baseline, [(2324, -9308, 11600)])
        for laps in (0, 1, 2):
            row = station.install("reset", 1, laps)
            t = station.date("reset", laps)
            _, (word,) = sample(row, [(t-3, -9308, 11600)])
            diff = [i-9308 for i, (a, b) in enumerate(zip(word, quiet, strict=True)) if a != b]
            self.assertEqual(diff, [-1])
            for edit in (False, True):
                result = station.replay("reset", 1, laps, flip=edit, extra=8704)
                self.assertEqual((result.at_turn, result.flag), (0, 1))
                self.assertEqual(result.following_high, 1 ^ edit)
                self.assertEqual(result.hits, () if edit else (t,))


if __name__ == "__main__":
    unittest.main()
