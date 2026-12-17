import re
import unittest
from pathlib import Path

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.flip.tag_relay_apex_flip import ALTERNATE, certificate, coordinate, landing, replay
from research.tag_relay_apex.overview.tag_relay_apex_land import ARRIVE
from research.tag_relay_apex.overview.tag_relay_apex_return import period


class ApexFlip(unittest.TestCase):
    def test_full_certificate(self):
        path = Path(__file__).resolve().parents[3] / "Rule30" / "TagRelayApexFlipCheck.lean"
        source = path.read_text()
        packed = re.findall(r"private def path(\d+) : Nat := (0x[0-9a-f]+)", source)
        self.assertEqual(len(packed), 16)
        for i, digits in packed:
            width, proof = certificate(int(i))
            self.assertGreaterEqual(width, 36)
            self.assertEqual(proof, int(digits, 16))

    def test_each_message(self):
        for i in range(16):
            for east in ("0", "1", "111011010010"):
                _, normal, changed = landing(i, "01001111010001", right=east, backend="python")
                self.assertEqual((normal, changed), (ARRIVE[i], ALTERNATE[i]))
                self.assertNotEqual(normal, changed)

    def test_coordinate(self):
        for k in (0, 1, 7, 16, 10**18):
            t, j = coordinate(k)
            self.assertEqual((t+260+16*k, j-109-7*k), (period(k), 0))
        with self.assertRaises(ValueError):
            coordinate(-1)
        with self.assertRaises(ValueError):
            certificate(16)
        with self.assertRaises(ValueError):
            landing(-1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_every_alarm_trace(self):
        for i in range(16):
            _, normal, edited = replay(i, left="011", right="101001")
            self.assertEqual(normal[1], (2109,) if i == 11 else ())
            self.assertEqual(edited[1], (2109,) if i in (0, 4, 13) else ())

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_inside_program(self):
        # 15 -> 0. At 0 the edit selects 5 instead of 2, then six
        # spins select 11 instead of 8. The final turn hears only 11.
        _, normal, edited = replay(15, 6, before=(0,), after=(0,), right="11")
        self.assertEqual(normal, ((8, 7), ()))
        self.assertEqual(edited, ((11, 5), (2109,)))


if __name__ == "__main__":
    unittest.main()
