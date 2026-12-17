import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.cyclic.scan.cyclic_scan import PIN
from research.cyclic.scan_trip.cyclic_scan_trip import (EARLY, OFF, LATE, FINAL, PAIRS, SIGNATURES, lean,
                              replay, seed)
from research.cyclic.scan_twin.cyclic_scan_twin import SPIN
from research.general.orbits.orbits import EXE
from research.two_feedback.five.two_feedback_five import PACKETS


class TripTests(unittest.TestCase):
    def test_command(self):
        for mode in (EARLY, OFF, LATE):
            n, ref, _ = SIGNATURES[mode]
            for extra in range(1 << (n+2)):
                z = FINAL + (PACKETS[mode] << 22) + (extra << 30)
                drive = []
                for _ in range(16):
                    drive.append(str(z % 4))
                    z ^= (z >> 1) | (z >> 2)
                self.assertEqual("".join(drive), PAIRS)
                self.assertEqual(z & ((1 << n)-1), ref)

    def test_certificate(self):
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        file = Path(__file__).resolve().parents[1] / "Rule30" / "CyclicScanTripTable.lean"
        self.assertEqual(out.getvalue().strip(), file.read_text().strip())

    def test_one_western_tape(self):
        seeds = [seed(f"{i:02b}", ("1201",)) for i in range(4)]
        self.assertEqual(len({x.data[:-11] for x in seeds}), 1)
        expected = (("01", "110", 17934), ("10", "000", None),
                    ("00", "011", 17947), ("01", "110", 17934))
        for i, want in enumerate(expected):
            z = replay(f"{i:02b}", east="11001", right="01101")
            self.assertEqual((z.final, z.rails, z.empty), want)
            if z.empty is not None:
                self.assertEqual(z.alarm, z.empty+41)
                self.assertEqual([w for _, w in z.commands], ["1", "10", "0", ""])

    def test_late_edits(self):
        self.assertEqual(replay("00", flips=[(1, "b")]).empty, 17947)
        self.assertEqual(replay("10", flips=[(1, "b")]).empty, 17934)
        self.assertIsNone(replay("00", flips=[(1, "a")]).empty)
        self.assertEqual(replay("01", flips=[(1, "a")]).empty, 17947)
        self.assertEqual(replay("00", extension=1).empty, 17934 + 26*129)

    def test_intermediate(self):
        plan = (SPIN, SPIN, SPIN, "1201")
        z = replay("01", plan)
        self.assertIsNone(z.contact)
        w = replay("01", plan, flips=[(2, "a")])
        self.assertIsNotNone(w.contact)
        self.assertEqual(z.stations[:3], w.stations[:3])
        self.assertNotEqual(z.stations[3:], w.stations[3:])

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_scan(self):
        x = replay("10", scan="1")
        self.assertEqual((x.layout.stage, x.stations[-1].tick, x.empty, x.alarm),
                         (14510, 14667, 472089, 472130))
        self.assertEqual(replay("00", scan="0").empty, 472076)
        self.assertIsNone(replay("01", scan="0").empty)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("01", scan="1")
        with self.assertRaises(ValueError):
            replay("10", flips=[(2, "a")])
        with self.assertRaises(ValueError):
            replay("11", extension=-1)


if __name__ == "__main__":
    unittest.main()
