import unittest

from research.hidden_tile.restart import hidden_tile_restart as restart
from research.hidden_tile.balance.hidden_tile_balance import BLOCKS, HEADER, PIN
from research.hidden_tile.difference.hidden_tile_difference import MARKER
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class RestartTest(unittest.TestCase):
    def test_nine_tick_growth(self):
        # Low bit is the site immediately east of the last fixed one.
        for p in range(2048):
            x = p
            for _ in range(9):
                x = (2 * x + 1) ^ (x | (x >> 1))
            self.assertEqual(x & 3, 2)

    def test_inverse(self):
        for target in ("0", "0011", "10001010011", "0110101010110"):
            for t in (0, 1, 2, 4, 8, 9, 17, 45):
                for clock in ("12", "21", restart.PULSE):
                    self.assertEqual(restart._inverse(target, t, clock),
                                     restart._inverse_python(target, t, clock))

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_both_quiet_entries(self):
        for n, guard in restart.GUARDS.items():
            east = 90 + 1140 * (n + 1)
            target = BLOCKS[0][-east - 11:] + HEADER + guard
            size = len(target)
            self.assertEqual(size, {2: 3771, 4: 6053}[n])
            first = -11 - size
            # Prepend the site immediately west of the inspected window
            # to keep the target origin even as in the full installation.
            seed = restart._inverse("0" + target, size, "21")[-size:]
            row = Row(seed, first, "0", "01")
            windows = [(t, -11, 9) for t in range(size)] + [(size, -11, size)]
            _, observed = sample(row, windows)
            self.assertEqual(observed.pop(), target)
            self.assertNotIn(MARKER, observed)

    def test_empty_record(self):
        row = restart.install([("", 0)])
        self.assertEqual((row.start, len(row.data)), (-5598, 5922))
        _, result = restart.replay([("", 0)])
        self.assertIsNone(result.first)
        self.assertEqual(result.restarts, ())

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_tie_restarts_and_mismatch_reports(self):
        for word, first in (("00", 56573), ("10", None), ("11", 57949)):
            _, r = restart.replay([("01", 1), (word, 1)])
            self.assertEqual(r.restarts, (33929,))
            self.assertEqual(r.first, first)
            self.assertEqual(r.patch_size, 234902)

    def test_invalid(self):
        for records in ([], [("x", 1)], [("1", -1)], [("0", 0), ("00110", 2)]):
            with self.assertRaises(ValueError):
                restart.install(records)
        with self.assertRaises(ValueError):
            restart.replay([("0", 0)], extra=-1)
