"""Check complete recurring raw windows before and after arbitrary late vetoes."""

import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.cedar.hidden_tile_cedar import STEP, prefix, replay
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs hidden_tile_pin and orbit_fast")
class CedarTests(unittest.TestCase):
    def test_literal(self):
        a, b = prefix(4, 0, 0), prefix(4, 0, 1)
        self.assertEqual((a.start, len(a.data)), (-4*STEP, 4*STEP+1))
        self.assertEqual(a.data[:-1], b.data[:-1])
        self.assertNotEqual(a[0], b[0])
        self.assertEqual(b.data[-2*STEP-1:], prefix(2).data)
        self.assertEqual(replay(0).selectors, "1")

    def test_cycle(self):
        self.assertEqual(replay(4, s=0).tapes, "0000")
        self.assertEqual(replay(4).tapes, "1111")
        for k in (0, 2):
            for kind in ("writer", "child"):
                edited = replay(4, veto=(k, kind))
                self.assertEqual(edited.tapes, "1"*(k+1)+"0"*(3-k))
                self.assertEqual(edited.selectors, "1"*(k+1)+"0"*(4-k))

    def test_alternate(self):
        self.assertEqual(replay(4, 1, 0).tapes, "1010")
        for kind in ("writer", "child"):
            self.assertEqual(replay(4, 1, 0, veto=(2, kind)).tapes, "1011")
            self.assertEqual(replay(4, 1, 0, veto=(0, kind)).tapes, "1101")
        with self.assertRaises(ValueError):
            replay(4, 1, 0, veto=(1, "writer"))


if __name__ == "__main__":
    unittest.main()
