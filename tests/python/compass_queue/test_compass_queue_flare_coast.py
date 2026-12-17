from pathlib import Path
import unittest

from research.compass_queue.flare_coast import compass_queue_flare_coast as coast


def source(suffix):
    path = Path(__file__).resolve().parents[3]/"Rule30"
    return (path/f"CompassQueueFlareCoast{suffix}.lean").read_text()


class Coast(unittest.TestCase):
    def test_certificates(self):
        cases = (("flare", "Proof", coast.FLARE, 24, 1378, 28, 23),
                 ("drum", "Drum", coast.DRUM, 18, 657, 26, 14))
        for name, module, plate, width, size, left, right in cases:
            roots = coast.certificate(plate, width)
            book, index, count = coast.pack(roots)
            self.assertEqual(count, size)
            self.assertEqual(max(r.before for r in roots), left)
            self.assertEqual(max(r.after for r in roots), right)
            text = source(module)
            self.assertIn(f"private def {name}Book : Nat := {book:#x}", text)
            self.assertIn(f"private def {name}Roots : Nat := {index:#x}", text)

    def test_drift(self):
        for p in (coast.DRUM, coast.FLARE):
            for i in range(p.period):
                x = sum(p.at(i+k*p.east) << k for k in range(3))
                self.assertEqual(coast.hop(x) & 1, p.at(i+p.drift))

    def test_predecessors(self):
        for width in range(1, 9):
            for y in range(4 << width):
                out = coast.hop(y) % (1 << width)
                self.assertEqual(coast.predecessor(out, width, y >> width), y)

    def test_separator(self):
        table = coast.separator()
        self.assertIn(f"private def table : Nat := {table:#x}", source("Time"))
        for n in (15, 16):
            overlap = coast.positions(coast.FLARE, n) & coast.positions(coast.FLARE, n, True)
            self.assertEqual(bool(overlap), n == 15)

    def test_too_short(self):
        with self.assertRaises(ValueError):
            coast.certificate(coast.FLARE, 2)
