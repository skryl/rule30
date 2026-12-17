import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.buffer.hidden_tile_buffer import addends, replay


class BufferTest(unittest.TestCase):
    def test_commands(self):
        self.assertEqual(addends("101", "111"), "GPG")
        self.assertEqual(addends("001", "001"), "GKK")
        with self.assertRaises(ValueError):
            addends("1", "00")

    def test_empty(self):
        _, r = replay("", backend="python")
        self.assertEqual((r.states, r.read, r.reports), ((0,), 351, ()))

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_carry_and_reset(self):
        for a, b, e in [("11", "01", 1), ("01", "01", 0)]:
            _, r = replay(addends(a, b))
            self.assertEqual(r.states, (0, 1, e))
            self.assertEqual(r.arrivals, (0, 847, 1660 + 17 * e))
            self.assertEqual(r.reports, (126179,) * e)
