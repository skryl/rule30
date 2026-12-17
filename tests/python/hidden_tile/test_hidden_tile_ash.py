"""Stationary raw Queue renewals and all-tick checks of site −8713."""

import unittest

from research.hidden_tile.ash.hidden_tile_ash import GAPS, PERIOD, STATION, prefix, replay
from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


@unittest.skipUnless(all(a.is_file() for a in (EXE, PIN, PRELOAD)),
                     "needs hidden_tile_pin, preload_fast and orbit_fast")
class AshTests(unittest.TestCase):
    def test_literal(self):
        a, b = prefix(1), prefix(1, 1)
        self.assertEqual(a.start, STATION-PERIOD)
        self.assertEqual(a.data[:-2], b.data[:-2])
        self.assertEqual((a.data[-2:], b.data[-2:]), ("01", "11"))
        self.assertEqual(prefix(2).data[PERIOD:], a.data)

    def test_oscillator(self):
        expected = tuple(PERIOD+t for t in GAPS)
        self.assertEqual(replay(2).differences, ())
        a = replay(2, selector=1)
        self.assertEqual((a.tapes, a.differences), ("10", expected))
        awake = replay(2, wake=1)
        self.assertEqual((awake.tapes, awake.differences), ("01", expected))
        for kind in ("writer", "child"):
            self.assertEqual(replay(2, wake=1, veto=(1, kind)).differences, ())

    def test_inputs(self):
        for n in (0, -2):
            with self.assertRaises(ValueError):
                prefix(n)
        with self.assertRaises(ValueError):
            replay(1, wake=1)
        with self.assertRaises(ValueError):
            replay(1, veto=(0, "child"))


if __name__ == "__main__":
    unittest.main()
