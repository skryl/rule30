from pathlib import Path
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.tag_short.tag_relay_apex_tag_short import COPIES, PERIOD, certificates, replay, starts


class ShortWordTest(unittest.TestCase):
    def test_overlap(self):
        self.assertEqual(starts("100111001010011100101"), (0, 10))
        with self.assertRaises(ValueError):
            replay(5, 0)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_raw(self):
        for i in range(16):
            replay(i, 6, right="011101")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_minimal(self):
        _, hits, hot = replay(5, 1)
        _, quiet, cold = replay(3, 1)
        self.assertEqual((hits, quiet), ((2107,), ()))
        self.assertEqual([t for t in range(PERIOD) if hot[t] != cold[t]], [2115])
        for j, u in enumerate(COPIES):
            self.assertEqual(hot[2115-j:2125-j], cold[u:u+10])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_proof_constants(self):
        root = Path(__file__).resolve().parents[3] / "Rule30"
        data = (root / "TagRelayApexTagShortData.lean").read_text()
        west = (root / "TagRelayApexTagWest.lean").read_text()
        for _, name, z in certificates():
            self.assertIn(z, west if name == "west" else data)


if __name__ == "__main__":
    unittest.main()
