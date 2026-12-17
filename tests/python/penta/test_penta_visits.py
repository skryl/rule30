from pathlib import Path
import tempfile
import unittest

from research.compass.tally.compass_tally import Board, calibration
from research.penta.visits.penta_visits import Taps, compile_runner, encode, gather, literal, replay, table


class Visits(unittest.TestCase):
    def test_layout(self):
        self.assertEqual(table("").rules, ("10000", "10", "10000", "0", ""))
        self.assertEqual(table("41").rules[-1], "0000101000")
        self.assertTrue(literal("4", "01").data.startswith("101000001000"))
        self.assertEqual(literal("41", "4").left, "0")
        self.assertEqual(literal("41", "4").right, "0")
        with self.assertRaises(ValueError):
            encode("5")

    def test_native(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/"penta_taps"
            compile_runner(path)
            _, z = gather(path, 3)
            self.assertEqual(z, gather(path, 3, "scalar")[1])
        for digit in range(5):
            q = Board(0, "0"+encode(str(digit))+"0")
            self.assertEqual(q.P, 2048)
            for i in range(2):
                values = []
                for j in (3*i+1, 3*i+2):
                    d = q.distance(j)
                    mask = sum(calibration(q.header, d, 1+(q.P*k << (3*i+1))) << k
                               for k in range(4))
                    values.extend([d, mask])
                self.assertEqual(z[digit, i], Taps(*values))
            for payload in ("", "4", "01234"):
                self.assertEqual(len(replay(z, payload, digit, 3)), 4)

    def test_generated_low_then_empty(self):
        # Raw taps from ./penta_taps 6 auto. The CLI recomputes them.
        rows = [(22, 29, 12), (38, 39, 12), (47, 49, 12), (54, 56, 12),
                (59, 61, 6), (68, 70, 12), (73, 76, 6)]
        z = {(3, i): Taps(a, 10, b, m) for i, (a, b, m) in enumerate(rows)}
        for payload in ("", "3", "411"):
            v = replay(z, payload, 3)
            self.assertEqual([s.command for s in v if s.empty], [6])
            self.assertEqual([s.command for s in v if s.high], [3])
            self.assertEqual((v[6].date, v[6].site), (1073741825, 1073741749))

    def test_header_free_reader_uses_table(self):
        rows = [(19, 21, 6), (26, 36, 12), (39, 41, 6), (45, 49, 12),
                (54, 56, 12), (60, 61, 12), (67, 69, 6)]
        z = {(4, i): Taps(a, 10, b, m) for i, (a, b, m) in enumerate(rows)}
        v = replay(z, "", 4)
        self.assertEqual([s.command for s in v if s.empty], [5, 6])
        self.assertTrue(replay(z, "1", 4)[6].high)
        self.assertFalse(replay(z, "3", 4)[6].high)
        self.assertFalse(replay(z, "3", 4)[6].empty)


if __name__ == "__main__":
    unittest.main()
