import io
import unittest
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.retime.watch_head_canal_retime import COLUMNS, PORTS, changes, lean, replay, seed


class CanalRetimeTests(unittest.TestCase):
    def test_table(self):
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        path = Path(__file__).resolve().parents[3] / "Rule30/WatchHeadCanalRetimeTable.lean"
        self.assertEqual(path.read_text(), out.getvalue())

    def test_unedited(self):
        for a in (0, 1):
            run = replay(str(a)+"1", n=1, right="1001001")
            self.assertEqual(run.controls, ())
            self.assertEqual(run.flips, ())
            self.assertEqual(run.bits, (a,)*26)
            self.assertEqual(run.rails, ((a, 1-a),)*25)
            self.assertEqual(run.alarm, 3375+13*a)

    def test_fixed_controls(self):
        for g, truth in (("wire", (0, 1)), ("early", (0, 0)),
                         ("late", (1, 1)), ("invert", (1, 0))):
            early, late = [replay(p, gates=[g]) for p in ("01", "11")]
            self.assertEqual(early.controls, late.controls)
            self.assertEqual((early.bits[-1], late.bits[-1]), truth)
            if g == "invert":
                self.assertEqual(early.flips, late.flips)
                self.assertEqual(early.flips, ((155, 481), (158, 479)))

    def test_pairs(self):
        for gates in product(PORTS, repeat=2):
            for p in ("01", "11"):
                run = replay(p, gates=gates, right="1100111")
                self.assertEqual(run.bits[-1], run.bits[2])

    def test_length(self):
        run = replay("01", n=2, gates=["invert"]*38, right="101")
        self.assertEqual(run.bits, (0, 1)*19+(0,))
        self.assertEqual(len(run.flips), 76)
        self.assertEqual(run.alarm, 1698+2*1677)

    def test_backend(self):
        gates = ["wire", "early", "invert", "late"]*3
        a = replay("11", gates=gates)
        b = replay("11", gates=gates, backend="python")
        self.assertEqual(a.controls, b.controls)
        self.assertEqual(a.flips, b.flips)
        self.assertEqual(a.packets, b.packets)
        self.assertEqual(a.rails, b.rails)
        self.assertEqual(a.alarm, b.alarm)

    def test_missing_packet(self):
        # Repeated controlled gates can themselves disturb a silent line.
        controls = replay("01", gates=["invert"]*12).controls
        row = Row(f"{0x28e0000+seed('00'):b}"[::-1], 534,
                  "".join(str(c >> 11 & 1) for c in COLUMNS), "110010")
        _, raw = sample(row, [(t, -3, 5) for t in range(1842)], flips=changes(row, controls))
        self.assertEqual(next(t for t, s in enumerate(raw) if s[3:] == "01"), 1833)
        self.assertEqual("".join(s[0] for s in raw).index("1001")+3, 1841)

    def test_errors(self):
        for gates in (["wire"]*13, ["unknown"]):
            with self.assertRaises(ValueError):
                replay("01", gates=gates)
        with self.assertRaises(ValueError):
            replay("00")


if __name__ == "__main__":
    unittest.main()
