from pathlib import Path
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import borrow_toggle_field as lib
from research.general.orbits.orbits import EXE


class Stock(TestCase):
    def test_one_literal(self):
        a, b = lib.layout(0), lib.layout(1)
        self.assertEqual((a.start, b.start, a.left, b.left), (5, 5, "0", "0"))
        self.assertEqual(a.right, b.right)
        self.assertEqual((len(a.data), len(a.right)), (196, 20))
        self.assertEqual((a.data[0], b.data[0]), ("0", "1"))
        self.assertEqual(a.data[1:], b.data[1:])

    def test_certificate(self):
        root = Path(__file__).resolve().parents[3]
        proof = root / "Rule30/LampStopBorrowToggleContactOctetFieldWire.lean"
        self.assertIn(f"checkpoints := {lib.clock():#x}\n", proof.read_text())

    def test_input_bounds(self):
        with self.assertRaises(ValueError):
            lib.layout(2)
        with self.assertRaises(ValueError):
            lib.observe(1, 6, updates=31)


@skipUnless(EXE.is_file(), "build orbit_fast")
class Field(TestCase):
    def test_two_phases(self):
        visits = []
        for d in (0, 1):
            _, taps, rows = lib.observe(d, 6)
            self.assertEqual(taps, (7, 5, 4, 2, 0, -3))
            self.assertEqual(len(rows), 33)
            self.assertEqual(len({w.digits[:5] for w in rows}), 32)
            for k, v in enumerate(rows):
                self.assertEqual(v.leading, d)
                self.assertEqual(v.registers[:3], (157+12288*k, 1, 1))
                for i in range(6):
                    if k >= (1 << i):
                        self.assertNotEqual(v.digits[i], rows[k-(1 << i)].digits[i])
            result = lib.cancel(d, taps, rows, 5)
            self.assertEqual(result[4:], (0, 1, 0))
            self.assertEqual(result[:4], (0, -3, 12443, 12441) if d
                             else (2, -3, 37020, 37018))
            visits.append([w.registers[3:] for w in rows])
        self.assertEqual(visits[0][2:], visits[1][:-2])

    def test_native_consistency(self):
        self.assertEqual(lib.observe(1, 2, backend="scalar")[1:],
                         lib.observe(1, 2)[1:])


if __name__ == "__main__":
    main()
