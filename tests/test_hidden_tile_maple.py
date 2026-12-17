"""Literal branching on generated contacts and the stationary Flare clock."""

import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.maple.hidden_tile_maple import PERIOD, STRIDE, load, replay
from research.general.orbits.orbits import EXE, sample


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs hidden_tile_pin and orbit_fast")
class MapleTests(unittest.TestCase):
    def test_literal(self):
        a = load("10110")
        b = load("00110")
        self.assertEqual((a.start, len(a.data)), (9, 242506))
        self.assertEqual(a.data[:-1], b.data[:-1])
        self.assertNotEqual(a.data[-1], b.data[-1])
        j = 302+121106*2-STRIDE
        for word, offset in (("10100", 4), ("10111", 7)):
            window = [(PERIOD, j-60, 120)]
            x = sample(a, window)[1][0]
            y = sample(load(word), window)[1][0]
            self.assertEqual([i for i in range(120) if x[i] != y[i]], [60-offset])

    def test_polarities(self):
        self.assertEqual(replay("1").first_break, 600)
        self.assertIsNone(replay("0").first_break)
        self.assertEqual(replay("001011101", short=True).tapes, "0011")
        for kind in ("writer", "child"):
            v = replay("001011101", veto=(2, kind), short=True)
            self.assertEqual((v.tapes, v.selectors), ("0010", "00000"))
            with self.assertRaises(ValueError):
                replay("001", veto=(0, kind), short=True)

    def test_negative_dependency(self):
        plain = replay("10110")
        self.assertEqual((plain.tapes, plain.pair, plain.echo), ("10", None, None))
        changed = replay("10110", veto=(0, "child"))
        self.assertEqual((changed.tapes, changed.selectors), ("11", "101"))
        self.assertEqual((changed.pair, changed.first_break, changed.echo),
                         (476174, 476174, 476175))


if __name__ == "__main__":
    unittest.main()
