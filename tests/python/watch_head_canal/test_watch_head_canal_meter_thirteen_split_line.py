import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.watch_head_canal.meter_thirteen_split_line.watch_head_canal_meter_thirteen_split_line import PAIRS, lean, replay


class ThirteenSplitLineTests(unittest.TestCase):
    def test_table(self):
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        path = Path(__file__).resolve().parents[3] / "Rule30/WatchHeadCanalMeterThirteenSplitLineTable.lean"
        self.assertEqual(path.read_text(), out.getvalue())

    def test_ordinary(self):
        for p in PAIRS:
            run = replay(p)
            self.assertEqual(run.edits, ())
            self.assertEqual(run.local, {"01": 21, "11": 34}.get(p))
            self.assertEqual(run.alarm, {"01": 1698, "11": 1711}.get(p))
            self.assertEqual(run.tapes[-1] == "", p[1] == "1")

    def test_distance(self):
        for n, right in ((0, "11"), (1, "1001001"), (4, "01110")):
            early = replay("01", n=n, right=right)
            late = replay("11", n=n, right=right)
            changed = replay("01", n=n, right=right[::-1], delay=True)
            self.assertEqual(changed.edits, ((4, 533*(n+1)+8),))
            self.assertEqual(changed.tapes[:4], early.tapes[:4])
            self.assertEqual(changed.tapes[4:], late.tapes[4:])
            self.assertEqual(changed.signal, late.signal)
            self.assertEqual(changed.packets, late.packets)
            self.assertEqual(changed.packets, tuple((t+13, d) for t, d in early.packets))
            self.assertEqual(changed.alarm, early.alarm+13)
            self.assertEqual(len(late.packets), 13*(n+1))
            self.assertEqual(late.packets[0], (155, 533*(n+1)-41))
            self.assertEqual(late.packets[-1], (late.fire, 0))
            self.assertEqual(late.up, 21+1677*(n+1))
            self.assertEqual(late.fire, late.up+5)
            self.assertEqual(late.alarm, late.up+13)

    def test_veto(self):
        for p in ("01", "11"):
            run = replay(p, veto=True, right="1101")
            self.assertEqual(run.edits, ((4, 539),))
            self.assertIsNone(run.alarm)
            self.assertIsNone(run.up)
            self.assertEqual(run.packets, ())

    def test_errors(self):
        with self.assertRaises(ValueError):
            replay("11", delay=True)
        with self.assertRaises(ValueError):
            replay("00", veto=True)
        with self.assertRaises(ValueError):
            replay("01", delay=True, veto=True)

    def test_backend(self):
        a = replay(delay=True)
        b = replay(delay=True, backend="python")
        self.assertEqual(a.signal, b.signal)
        self.assertEqual(a.tapes, b.tapes)
        self.assertEqual(a.packets, b.packets)
        self.assertEqual(a.alarm, b.alarm)


if __name__ == "__main__":
    unittest.main()
