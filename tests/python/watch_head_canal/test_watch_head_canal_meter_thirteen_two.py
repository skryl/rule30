import io
import unittest
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path

from research.watch_head_canal.meter_thirteen_two.watch_head_canal_meter_thirteen_two import PAIRS, lean, replay, seed


class ThirteenTwoTests(unittest.TestCase):
    def test_certificate(self):
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        table = Path(__file__).resolve().parents[3] / "Rule30/WatchHeadCanalMeterThirteenTwoTable.lean"
        self.assertEqual(out.getvalue(), table.read_text())

    def test_natural(self):
        self.assertEqual(seed("00") ^ seed("10"), 1 << 5)
        self.assertEqual(seed("00") ^ seed("01"), 1 << 9)
        for data, tapes in (("00", ("00", "0", "", "")),
                            ("01", ("01", "1", "1", "")),
                            ("10", ("10", "01", "1", "")),
                            ("11", ("11", "11", "11", "1"))):
            for right in ("0", "1", "001101101"):
                run = replay(data, right=right)
                self.assertEqual(run.tapes, tapes)
                self.assertEqual(run.edits, ())
                self.assertEqual(run.trace.empty, 33 if data == "11" else None)
                self.assertEqual(run.trace.remote, 74 if data == "11" else None)

    def test_independent_writes(self):
        for p, q, r in product(PAIRS, repeat=3):
            with self.subTest(input=p, first=q, writes=r):
                run = replay(p, first=q, writes=r)
                self.assertEqual(run.records, (p, q, r))
                self.assertEqual(run.mark, r == "11")
                self.assertEqual(run.trace.alarm, 33 if r == "11" else None)

    def test_mark(self):
        for p, b in product(PAIRS, range(2)):
            r = replay(p, mark=b)
            self.assertEqual(r.edits, () if (p == "11") == bool(b) else ((8, 6),))
            self.assertEqual(r.trace.contact, 13 if b else None)
            self.assertEqual(r.trace.alarm, 33 if b else None)
            self.assertEqual(r.trace.remote, 74 if b else None)

    def test_backend(self):
        for p in PAIRS:
            fast = replay(p, right="111010001")
            slow = replay(p, right="111010001", backend="python")
            self.assertEqual(fast.tapes, slow.tapes)
            self.assertEqual(fast.trace.commands, slow.trace.commands)
            self.assertEqual(fast.trace.alarm, slow.trace.alarm)


if __name__ == "__main__":
    unittest.main()
