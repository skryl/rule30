"""The disjoint match can drive a separate phase-34 program."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_pair import slot
from research.hidden_tile.follow.hidden_tile_follow_pair_bridge import install, replay
from research.hidden_tile.follow.hidden_tile_follow_pair_bridge_proof import lean


class Bridge(unittest.TestCase):
    def test_certificates(self):
        source = REPO_ROOT/"Rule30/HiddenFollowPairBridgeCheck.lean"
        self.assertEqual(source.read_text(), lean())

    def test_install(self):
        x = install("01", "10", site=-7, western="011001", left="110")
        self.assertEqual((x.start, x.left, x.right), (-13, "110", slot(0, 0)))
        self.assertEqual(x.data[:6], "011001")
        self.assertEqual(x.data[6+764:], slot(0, 1)+slot(1, 0))
        with self.assertRaises(ValueError):
            install("0", "110")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_first_wins(self):
        for a, b, u, v in product("01", repeat=4):
            _, t = replay(a+b, u+v, site=150, western="1001011", left="101")
            self.assertEqual(t, 744 if a == u == "1" else 1084 if b == v == "1" else None)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_late_activation(self):
        prefix = "01"*15
        _, t = replay(prefix+"11", "10"*15+"11")
        self.assertEqual(t, 10944)


if __name__ == "__main__":
    unittest.main()
