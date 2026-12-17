import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.sweep.hidden_tile_sweep import replay


class SweepTest(unittest.TestCase):
    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_report_pass_report(self):
        _, result = replay([("0", 1), ("1", 1), ("0", 1)])
        self.assertEqual(result.restarts, (27659, 55318, 72564))
        self.assertEqual(result.reports, (16184, 71502))
        self.assertEqual(result.terminal_pulses, (72574, 72588, 72602))

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_large_shortfall(self):
        _, result = replay([("", 3), ("", 1)])
        self.assertEqual(result.reports[0], 5100)
        self.assertEqual(result.reports[-1], result.restarts[0] + 5100)

    def test_empty(self):
        _, result = replay([], extra=28, backend="python")
        self.assertEqual(result.reports, ())
        self.assertEqual(result.terminal_pulses, (12, 26))
