import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.watch_head_canal.meter_thirteen_link.watch_head_canal_meter_thirteen_link import PAIRS, VETO, lean, replay


class ThirteenLinkTests(unittest.TestCase):
    def test_table(self):
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        path = Path(__file__).resolve().parents[3] / "Rule30/WatchHeadCanalMeterThirteenLinkTable.lean"
        self.assertEqual(path.read_text(), out.getvalue())

    def test_ordinary(self):
        for p in PAIRS:
            run = replay(p)
            self.assertEqual(run.edits, ())
            self.assertEqual(run.alarm, 1698 if p == "11" else None)
            self.assertEqual(run.source[-1], "" if p == "11" else "1")
            self.assertEqual(run.receiver[-1], run.source[-1])

    def test_distance(self):
        for n, right in ((0, "11"), (1, "1001001"), (4, "01110")):
            run = replay(n=n, right=right)
            self.assertEqual(len(run.packets), 13*(n+1))
            self.assertEqual(run.packets[0], (142, 533*(n+1)-41))
            self.assertEqual(run.packets[-1], (run.fire, 0))
            self.assertEqual(run.up, 8+1677*(n+1))
            self.assertEqual(run.fire, run.up+5)
            self.assertEqual(run.alarm, run.up+13)

    def test_veto(self):
        for number, (t, i) in enumerate(VETO):
            run = replay(veto=number, right="1101")
            self.assertEqual(run.edits, ((t, 533+i),))
            self.assertIsNone(run.alarm)
            self.assertIsNone(run.up)
            self.assertEqual(run.packets, ())

    def test_delay(self):
        run = replay(delay=True, right="1110110")
        self.assertEqual(run.edits, ((1685, 2),))
        self.assertEqual((run.up, run.fire, run.alarm), (1698, 1703, 1711))
        self.assertEqual(run.receiver[-7:], ("1", "01", "1", "01", "1", "0", ""))

    def test_backend(self):
        a = replay(delay=True)
        b = replay(delay=True, backend="python")
        self.assertEqual(a.receiver, b.receiver)
        self.assertEqual(a.packets, b.packets)
        self.assertEqual(a.alarm, b.alarm)


if __name__ == "__main__":
    unittest.main()
