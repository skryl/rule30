import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.cyclic.scan.cyclic_scan import PIN
from research.cyclic.scan_tempo.cyclic_scan_tempo import BRIDGE, CASES, FULL, PAIRS, Plan, layout, lean, replay, seed
from research.general.orbits.orbits import EXE


class TempoTests(unittest.TestCase):
    def test_all_east(self):
        for e in range(2):
            for u in range(128):
                z = BRIDGE + (e << 16) + (u << 17)
                for pair in PAIRS:
                    self.assertEqual(z % 4, int(pair))
                    z ^= (z >> 1) | (z >> 2)
                self.assertIn(z % 256 - (1-e), CASES)

    def test_lean(self):
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        file = Path(__file__).resolve().parents[3] / "Rule30" / "CyclicScanTempoTable.lean"
        self.assertEqual(out.getvalue().strip(), file.read_text().strip())

    def test_direction(self):
        a = replay("")
        self.assertEqual((a.first_packet, a.contact, a.empty, a.monitor),
                         (388, 18577, 18597, 18638))
        self.assertEqual([w for _, w, _ in a.commands], ["1", "10", "0", ""])
        for key in ("scan", "early1", "late1", "saved0", "live0", "port", "timing"):
            b = replay("", edits=(key,))
            self.assertEqual((b.timing, b.empty, b.monitor), (1, 18584, 18625))
        self.assertEqual(replay("", edits=("port", "timing")).empty, a.empty)
        # An odd number of Duet pins changes the baseline to the earlier run.
        p = Plan("1")
        b, c = replay("", p), replay("", p, edits=("timing",))
        self.assertEqual((b.timing, c.timing, c.empty-b.empty), (1, 0, 13))

    def test_veto(self):
        for args in (dict(veto=True), dict(edits=("veto",)), dict(edits=("timing", "veto"))):
            a = replay("", **args)
            self.assertEqual((a.first_packet, a.contact, a.empty, a.monitor), (None,)*4)
        self.assertEqual(replay("", veto=True, edits=("veto",)).empty, 18597)
        self.assertEqual(replay("", extension=1).empty, 18597 + 26*129)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_one_installation(self):
        w = layout(1, FULL).width
        self.assertEqual(seed("0").data[:w], seed("1").data[:w])
        a, b = replay("0"), replay("1")
        self.assertEqual((a.empty, b.empty), (465173, 465160))
        self.assertEqual((a.timing, b.timing), (0, 1))
        self.assertEqual(a.layout, b.layout)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("", extension=-1)
        with self.assertRaises(ValueError):
            replay("", edits=("timing", "timing"))
        with self.assertRaises(ValueError):
            replay("", edits=("live7",))


if __name__ == "__main__":
    unittest.main()
