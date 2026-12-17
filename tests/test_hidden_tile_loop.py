import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.loop.hidden_tile_loop import install, replay


class LoopTest(unittest.TestCase):
    def test_input(self):
        a = install("P", 0)
        b = install("P", 1)
        self.assertEqual(a.start, -1036)
        self.assertEqual([a.start + i for i, (x, y) in enumerate(zip(a.data, b.data)) if x != y], [5])

    def test_empty(self):
        self.assertEqual(replay("", backend="python")[1].outputs, "")

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_memory(self):
        _, q = replay("P" * 24, clear=8)
        self.assertEqual(q.outputs, "1" * 24)
        self.assertEqual(q.intervention, (7470, -1264))
        self.assertEqual(q.changed, "1" * 8 + "0" * 16)
        self.assertEqual(replay("P" * 24, False)[1].outputs, "0" * 24)

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_recovery(self):
        _, q = replay("GPK" * 6, clear=3)
        self.assertEqual(q.outputs, "110" * 6)
        self.assertEqual(q.changed, "110000" + "110" * 4)

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for longer cases")
    def test_nested_cones(self):
        a = install("GPKPGPK", 0)
        b = install("GPKPGPK" + "PPX" * 8, 0)
        self.assertEqual(a.data, b.data[-len(a.data):])
