import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_bobbin.overview.forward_loom_bobbin import X, Y
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.braid.tag_relay_apex_braid import MESSAGES, SPINS
from research.tag_relay_apex.braid_keep.tag_relay_apex_braid_keep import replay
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.tag_relay_apex.braid.tag_relay_apex_braid import controls


class Keep(unittest.TestCase):
    def test_both_routes(self):
        face, edges = controls(2)
        for i, j, label in ((4, 2, 7), (4, 7, 7), (3, 7, 15)):
            raw = MESSAGES[i] ^ (1 << j)
            z, width, _ = _certificate(int(face[::-1], 2) | (raw << 369), 407, edges)
            out = (label-SPINS[2]) % 16
            self.assertGreaterEqual(width, WIDTHS[out])
            self.assertEqual(z % (1 << WIDTHS[out]), PHASES[out])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_extra_record(self):
        edit, queues = replay("10", 179)
        self.assertEqual(edit, (52340, 179))
        self.assertEqual(queues[2], "000"+Y)
        self.assertEqual(queues[3], "00"+Y+X)
        self.assertEqual(queues[5], Y+X)


if __name__ == "__main__":
    unittest.main()
