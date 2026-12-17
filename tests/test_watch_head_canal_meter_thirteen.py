import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from research.watch_head_canal.meter_thirteen.watch_head_canal_meter_thirteen import ALL, inspect, installed, lean, replay


class ThirteenTests(unittest.TestCase):
    def test_certificate(self):
        out = io.StringIO()
        with redirect_stdout(out):
            lean()
        table = Path(__file__).resolve().parents[1] / "Rule30/WatchHeadCanalMeterThirteenTable.lean"
        self.assertEqual(out.getvalue(), table.read_text())

    def test_natural(self):
        for n in (0, 1):
            t = 2860+1677*n
            r = replay(n)
            self.assertEqual(r.commands[-4:], (
                (t, "1", "10"), (t+7, "10", ""), (t+13, "0", ""), (t+20, "", "")))
            self.assertEqual((r.contact, r.empty, r.alarm, r.remote), (t, t+20, t+20, t+61))
            q = replay(n, "0")
            self.assertEqual((q.contact, q.empty, q.alarm, q.remote), (None,)*4)
            self.assertTrue(all(w in ("1", "11") for _, w, _ in q.commands))

    def test_both_contacts(self):
        for j in (0, 3, 27, 199):
            t = 13*j
            for a in ("stop", "tail"):
                r = replay(0, "0", **{a: j})
                self.assertEqual((r.empty, r.alarm, r.remote), (t+20, t+20, t+61))
                self.assertEqual(r.commands[-4][2], "11" if a == "tail" else "10")

    def test_all_assignments(self):
        for bits in ALL:
            with self.subTest(bits=bits):
                r = replay(0, bits[0], tests=bits[1:])
                self.assertEqual(r.alarm, 2880 if bits == "111111" else None)

    def test_free_continuation(self):
        for period in ("0", "1", "10", "101100011"):
            for b in range(16):
                r = inspect(installed(1+2*b, period), 90, "python")
                self.assertEqual((r.contact, r.alarm, r.remote), (0, 20, 61))
        for z, t in ((22, None), (246, 13), (918, 26), (1814, 39), (2326, 65)):
            r = inspect(installed(z), 250)
            self.assertEqual(r.contact, t)

    def test_backend(self):
        r = replay(backend="python")
        self.assertEqual(r.commands, replay().commands)
        self.assertEqual(r.alarm, 2880)


if __name__ == "__main__":
    unittest.main()
