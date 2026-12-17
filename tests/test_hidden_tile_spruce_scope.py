"""Verify shorter receivers and the delayed 15-bit alias."""

import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.spruce_scope.hidden_tile_spruce_scope import HORIZONTAL, VERTICAL, observe
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs hidden_tile_pin and orbit_fast")
class ScopeTests(unittest.TestCase):
    def test_encodings(self):
        self.assertEqual(int(HORIZONTAL[::-1], 2), 0x1af9)
        self.assertEqual(int(VERTICAL, 2), 0xea09)

    def test_complete_schedule(self):
        for b, veto in [(0, None), (1, None)] + [(1, k) for k in range(4)]:
            with self.subTest(b=b, veto=veto):
                r = observe(b, veto)
                hits = (6255,) if b and veto is None else ()
                self.assertEqual(r.band, hits)
                self.assertEqual(r.across, hits)
                self.assertEqual(r.vertical, hits)
                self.assertEqual(r.suffix, (6888,) if veto == 3 else hits)
                if veto == 3:
                    self.assertEqual(r.trace[6873:6889], "0"+VERTICAL[1:])


if __name__ == "__main__":
    unittest.main()
