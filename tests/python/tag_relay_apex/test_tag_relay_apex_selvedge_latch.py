"""Independent certificate recovery and finite repeated storage trials."""
from pathlib import Path
import re
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.selvedge_latch.tag_relay_apex_selvedge_latch import certificate, replay


class Controls(unittest.TestCase):
    def test_certificates(self):
        f = Path(__file__).resolve().parents[3] / "Rule30/TagRelayApexSelvedgeLatchCheck.lean"
        paths = dict(re.findall(r"path([01]{2}) : Nat := (0x[0-9a-f]+)", f.read_text()))
        for s in range(2):
            for d in range(2):
                self.assertEqual(certificate(s, d), int(paths[f"{s}{d}"], 16))

    def test_invalid(self):
        self.assertRaises(ValueError, certificate, 0, 2)
        self.assertRaises(ValueError, replay, 1, -1, ".")
        self.assertRaises(ValueError, replay, 0, 0, "*")


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                     "build orbit_fast and preload_fast to check complete programs")
class Physical(unittest.TestCase):
    def test_silent_storage(self):
        for ops, bits in ((".!", (0, 0, 1)), ("!.", (0, 1, 1)),
                          ("!!", (0, 1, 0)), ("10", (0, 1, 0))):
            a, b, changed = replay(0, 0, ops)
            self.assertEqual(a.hits, (55281,))
            self.assertEqual(b.phases[:-1], tuple(14+i for i in bits))
            self.assertEqual(b.hits, () if bits[-1] else a.hits)
            self.assertEqual(changed, (55287,) if bits[-1] else ())

    def test_last_write(self):
        a, b, changed = replay(0, 1, "01")
        self.assertEqual(a.hits, ())
        self.assertEqual(b.hits, (55195,))
        self.assertEqual(changed, (55201,))


if __name__ == "__main__":
    unittest.main()
