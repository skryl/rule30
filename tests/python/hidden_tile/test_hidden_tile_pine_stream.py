"""Check finite prefixes and edits of indefinitely recurring registers."""

import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.pine_stream.hidden_tile_pine_stream import STEP, boot, memory, prefix, replay
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs hidden_tile_pin and orbit_fast")
class StreamTests(unittest.TestCase):
    def test_suffix(self):
        self.assertEqual(prefix(5, 0, 1).data[-3*STEP-1:], prefix(3, 0, 1).data)
        self.assertEqual(prefix(5, 0, 0).data[:-1], prefix(5, 0, 1).data[:-1])
        self.assertEqual(replay(0, 1, 0).states, "0")

    def test_hold(self):
        self.assertEqual(replay(5).states, "111111")
        for kind in ("writer", "child"):
            self.assertEqual(replay(5, veto=(2, kind)).states, "111000")

    def test_memory(self):
        a, b = boot(4, 0), boot(4, 1)
        self.assertEqual(a.start, b.start)
        self.assertEqual([a.start+i for i, (x, y) in enumerate(zip(a.data, b.data)) if x != y], [66])
        self.assertEqual(memory(4).states, "11111")
        self.assertEqual(memory(4, b=0).states, "00000")
        self.assertEqual(memory(4, s=0).states, "00000")
        for kind in ("writer", "child"):
            self.assertEqual(memory(4, veto=kind).states, "00000")

    def test_toggle(self):
        self.assertEqual(replay(5, 1, 0).states, "010101")
        for kind in ("writer", "child"):
            self.assertEqual(replay(5, 1, 0, veto=(2, kind)).states, "010010")


if __name__ == "__main__":
    unittest.main()
