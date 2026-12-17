import re
import unittest
from pathlib import Path

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.reset.tag_relay_apex_reset import certificate, replay


class ApexReset(unittest.TestCase):
    def test_carrier(self):
        source = (Path(__file__).resolve().parents[3] / "Rule30" / "TagRelayApexResetLane.lean").read_text()
        digits = re.search(r"private def path : Nat := (0x[0-9a-f]+)", source)
        self.assertEqual(certificate(), int(digits.group(1), 16))

    def test_unknown_cursor(self):
        with self.assertRaises(ValueError):
            replay(5, 3)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_all_labels(self):
        for cursor in (0, 2):
            for i in range(16):
                _, old, new = replay(i, cursor, right="11000101")
                self.assertEqual((old, new), (int(i == 5), 1))


if __name__ == "__main__":
    unittest.main()
