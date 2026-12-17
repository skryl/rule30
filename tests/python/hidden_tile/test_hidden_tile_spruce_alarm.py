"""Check every sampled tick and each of the four individual contact edits."""

import unittest

from research.hidden_tile.balance.hidden_tile_balance import PIN
from research.hidden_tile.spruce_alarm.hidden_tile_spruce_alarm import MARKER, alarm
from research.general.orbits.orbits import EXE


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "needs hidden_tile_pin and orbit_fast")
class SpruceAlarmTests(unittest.TestCase):
    def test_ordinary(self):
        self.assertEqual(MARKER, "0111110101110100011")
        self.assertEqual(alarm(0).hits, ())
        self.assertEqual(alarm(1).hits, (6255,))

    def test_edits(self):
        for i in range(4):
            run = alarm(1, veto=i)
            self.assertEqual(run.hits, ())
            self.assertEqual(run.launch[10], "0")
        self.assertEqual(alarm(1, veto=3).launch, MARKER[:10]+"0"+MARKER[11:])


if __name__ == "__main__":
    unittest.main()
