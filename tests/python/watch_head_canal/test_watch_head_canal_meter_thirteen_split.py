import io
import unittest
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path

from research.watch_head_canal.meter_thirteen_split.watch_head_canal_meter_thirteen_split import PAIRS, lean, replay, sample_time, seed


class ThirteenSplitTests(unittest.TestCase):
    def test_table(self):
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        path = Path(__file__).resolve().parents[3] / "Rule30/WatchHeadCanalMeterThirteenSplitTable.lean"
        self.assertEqual(path.read_text(), out.getvalue())

    def test_natural(self):
        self.assertEqual(seed("00") ^ seed("10"), 1 << 11)
        self.assertEqual(seed("00") ^ seed("01"), 1 << 7)
        self.assertEqual([sample_time(i) for i in range(15)],
                         [0, 1, 2, 3, 4, 5, 13, 14, 16, 19, 20, 21, 26, 33, 34])
        for p, right in product(PAIRS, ("0", "1", "0100110110")):
            result = replay(p, right=right)
            self.assertEqual(result.edits, ())
            self.assertEqual(result.tapes[4], {"00": "1", "10": "01", "01": "101", "11": "0101"}[p])
            if p[1] == "0":
                self.assertEqual(set(result.sites), {"1"})
                self.assertIsNone(result.alarm)
            else:
                self.assertEqual(result.sites, ("0",) if p == "01" else ("1", "0"))
                self.assertEqual(result.tapes[-4:], ("01", "1", "0", ""))
                self.assertEqual(result.alarm, 21 if p == "01" else 34)
                self.assertEqual(result.fire, result.alarm-8)

    def test_all_assignments(self):
        results = {p: replay(p) for p in PAIRS}
        for p, q in product(PAIRS, repeat=2):
            with self.subTest(input=p, chosen=q):
                test = replay(p, writes=q, right="1110101")
                self.assertEqual(test.tapes, results[p].tapes[:4]+results[q].tapes[4:])
                self.assertEqual(test.sites, results[q].sites)
                self.assertEqual(test.alarm, results[q].alarm)

    def test_backend(self):
        for p in PAIRS:
            a = replay(p, writes="11", backend="python")
            b = replay(p, writes="11")
            self.assertEqual(a.tapes, b.tapes)
            self.assertEqual(a.alarm, b.alarm)


if __name__ == "__main__":
    unittest.main()
