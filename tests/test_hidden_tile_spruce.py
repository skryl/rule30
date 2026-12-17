"""Independent second-clock bands, first-patch replacement and three vetoes."""

import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.spruce.hidden_tile_spruce import CONTACTS, load, replay, tap
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs hidden_tile_pin and orbit_fast")
class SpruceTests(unittest.TestCase):
    def test_literal(self):
        a, b = load(0), load(1)
        self.assertEqual((a.start, len(a.data)), (-26462, 30802))
        self.assertEqual((a.start, a.left, a.right), (b.start, b.left, b.right))
        self.assertEqual([a.start+i for i, (x, y) in enumerate(zip(a.data, b.data)) if x != y], [66])

    def test_read(self):
        self.assertEqual([tap(j) for j in (1, 4, 6, 9)], [29, 24, 20, 13])
        self.assertEqual(replay(0).bits, "0000")
        self.assertEqual(replay(1).bits, "1111")

    def test_veto(self):
        for i, bits in enumerate(("1000", "1000", "1110")):
            result = replay(1, veto=i)
            self.assertEqual(result.bits, bits)
            self.assertEqual(result.flips, (CONTACTS[i],))


if __name__ == "__main__":
    unittest.main()
