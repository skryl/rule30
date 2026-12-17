import re
import unittest
from pathlib import Path

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.tag.tag_relay_apex_tag import PERIOD
from research.tag_relay_apex.tag_latch.tag_relay_apex_tag_latch import LAP, LATCH, PRINT, SELECT, certificate, replay


class ApexTagLatch(unittest.TestCase):
    def test_reproduce_certificates(self):
        base = Path(__file__).resolve().parents[3] / "Rule30"
        for kind, site, labels in (("Select", SELECT, tuple(range(16))), ("Latch", LATCH, (5, 8))):
            source = (base / f"TagRelayApexTag{kind}Check.lean").read_text()
            paths = re.findall(r"private def path(\d+) : Nat := (0x[0-9a-f]+)", source)
            self.assertEqual(tuple(int(k) for k, _ in paths), labels)
            for k, digits in paths:
                i = int(k)
                out, path = certificate(i, site)
                self.assertEqual(path, int(digits, 16))
                if site == LATCH:
                    self.assertEqual(out, 3 if i == 5 else 5)
                else:
                    self.assertEqual(out, 6 if i == 15 else PRINT[i])

    def test_unknown_edits(self):
        with self.assertRaises(ValueError):
            certificate(9, LATCH)
        with self.assertRaises(ValueError):
            replay(3, 1, ((1, LATCH),))
        with self.assertRaises(ValueError):
            replay(3, 1, ((0, LATCH), (0, SELECT)))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_late_stop(self):
        ordinary = replay(3, 3, right="11010")
        edited = replay(3, 3, ((1, LATCH),), right="11010")
        self.assertEqual(ordinary.hits, ())
        self.assertEqual(edited.hits, tuple(2*LAP + PERIOD*k + 2109 for k in range(3)))
        self.assertEqual(edited.words, ("011", "11", "1")*2 + ("",)*4)
        self.assertEqual(tuple(a for a, _ in edited.generated), (0, 0, 1))
        changed = [t for t, (a, b) in enumerate(zip(ordinary.column, edited.column)) if a != b]
        self.assertEqual(changed, [2*LAP + PERIOD*k + 2115 for k in range(4)])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_rearm(self):
        r = replay(5, 3, ((0, LATCH), (1, LATCH)), right="111")
        self.assertEqual(r.words, ("",)*3 + ("011", "11", "1") + ("",)*4)
        self.assertEqual(tuple(a for a, _ in r.generated), (1, 0, 1))
        self.assertEqual(r.hits, tuple(PERIOD*k+2109 for k in (0, 1, 2, 6, 7, 8)))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_omit_only_last_three(self):
        r = replay(10, 2, ((0, SELECT),), right="1")
        self.assertEqual(r.words, ("1011011", "011011", "11011", "1011", "011", "11", "1011"))
        self.assertEqual(r.hits, ())


if __name__ == "__main__":
    unittest.main()
