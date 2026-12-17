import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.siren.hidden_tile_siren import _row, install, replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class SirenTest(unittest.TestCase):
    def test_terminal(self):
        row = install([])
        self.assertEqual((len(row.left), len(row.right), len(row.data)), (728, 26, 97))
        _, result = replay([], backend="python")
        self.assertEqual(result.short_after_completion, (12, 26, 40))
        self.assertIsNone(result.first)

    def test_arbitrary_east(self):
        row = install([])
        for bits in ("0", "1", "1100101", "011011010101"):
            x = Row(row.data[:88], 0, row.left, bits)
            _, data = sample(x, [(t, -649, 737) for t in range(56)], "python")
            self.assertEqual(data, [_row(t % 14) for t in range(56)])

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_recovery(self):
        queries = [("", 0)]
        _, result = replay(queries, full=True)
        self.assertEqual(result.completion, 4530)
        self.assertIsNone(result.first)
        self.assertEqual(result, replay(queries)[1])
        _, result = replay([("1", 1)])
        self.assertEqual(result.short_after_completion, (16952, 16966, 16980))
        self.assertIsNone(result.first)
        _, result = replay([("0", 1)])
        self.assertEqual(result.first, 16184)

    def test_invalid(self):
        for queries in ([("x", 1)], [("", -1)]):
            with self.assertRaises(ValueError):
                install(queries)
