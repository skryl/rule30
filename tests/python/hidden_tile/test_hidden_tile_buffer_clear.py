import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.buffer_clear.hidden_tile_buffer_clear import check, install, raw


class ClearTest(unittest.TestCase):
    def test_invalid(self):
        for commands, index in [("G", 1), ("K", 0), ("P", -1)]:
            with self.assertRaises(ValueError):
                check(commands, index)

    def test_bits(self):
        self.assertEqual(raw("00011011"), "KPXG")
        with self.assertRaises(ValueError):
            raw("1")

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_independent(self):
        a = install(raw("0101"))
        b = install(raw("1101"))
        c = install(raw("1001"))
        self.assertEqual(a.data[:-854], b.data[:-854])
        self.assertNotEqual(a.data[-854:-26], b.data[-854:-26])
        self.assertEqual(a.data[-26:], b.data[-26:])
        self.assertNotEqual(b.data[:-932], c.data[:-932])
        self.assertEqual(b.data[-932:], c.data[-932:])

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_pivotal_and_masked(self):
        _, p = check("GP", 0)
        self.assertEqual((p.tick, p.site), (782, 18464))
        self.assertEqual((p.carries, p.altered), ((1, 1), (0, 0)))
        self.assertEqual((p.reports, p.altered_reports), ((126179,), ()))
        _, g = check("GG", 0)
        self.assertEqual(g.altered, (0, 1))
        self.assertEqual(g.reports, g.altered_reports)
