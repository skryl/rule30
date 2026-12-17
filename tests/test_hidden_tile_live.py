import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.live.hidden_tile_live import preview, replay


class LiveTest(unittest.TestCase):
    def test_alternating(self):
        self.assertEqual(replay(6, backend="python")[1].switches, "010101")
        self.assertEqual(replay(6, 1, backend="python")[1].switches, "101010")

    def test_mask(self):
        q = replay(6, clear=2, backend="python")[1]
        self.assertEqual(q.intervention, (186, -130))
        self.assertEqual(q.changed, q.switches)
        self.assertEqual(replay(6, clear=1, backend="python")[1].changed, "011010")

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for larger prefixes")
    def test_cut(self):
        a, b = preview(12), preview(24)
        self.assertEqual(a.data, b.data[-len(a.data):])
        q = replay(48, 1, clear=22)[1]
        self.assertEqual(q.switches, "10" * 24)
        self.assertEqual(q.changed, "10" * 11 + "1" + "10" * 12 + "1")
