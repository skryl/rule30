import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.watch_head_canal.meter.watch_head_canal_meter import ALL, lean, replay


class MeterTests(unittest.TestCase):
    def test_certificate(self):
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        table = Path(__file__).resolve().parents[3] / "Rule30/WatchHeadCanalMeterTable.lean"
        self.assertEqual(out.getvalue(), table.read_text())

    def test_natural(self):
        for n in (0, 1):
            t = 4654+3354*n
            r = replay(n)
            self.assertEqual(r.commands[-4:], (
                (t, "1", "10"), (t+19, "10", ""), (t+26, "0", ""), (t+45, "", "")))
            self.assertEqual((r.empty, r.alarm), (t+45, t+73))
            for q in (replay(n, "0"), replay(n, cancel=True)):
                self.assertEqual((q.empty, q.alarm), (None, None))
                self.assertTrue(all(w in ("1", "11") for _, w, _ in q.commands))

    def test_both_contacts(self):
        for j in (0, 3, 27, 199):
            t = 26*j
            for a in ("stop", "tail"):
                r = replay(0, "0", **{a: j})
                self.assertEqual((r.empty, r.alarm), (t+45, t+73))
                self.assertEqual(r.commands[-4][2], "11" if a == "tail" else "10")

    def test_all_assignments(self):
        for bits in ALL:
            with self.subTest(bits=bits):
                r = replay(0, bits[0], tests=bits[1:])
                self.assertEqual(r.alarm, 4727 if bits == "111111" else None)

    def test_backend(self):
        r = replay(backend="python")
        self.assertEqual(r.commands, replay().commands)
        self.assertEqual(r.alarm, 4727)


if __name__ == "__main__":
    unittest.main()
