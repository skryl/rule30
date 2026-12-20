from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import borrow_bell_eighteen as lib
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Eighteen(TestCase):
    def test_inlet(self):
        a, b = (lib.install(i) for i in (0, 1))
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.left, b.left)
        self.assertEqual(a.data[:-1], b.data[:-1])
        self.assertEqual(a.start+len(a.data)-1, 7)
        for bit in (0, 1):
            y = lib.observe(lib.install(bit, east="10011"), 0, 32)
            self.assertEqual(y.marks, tuple(21+18*i for i in range(32)))
            self.assertEqual(y.alarms, y.marks if bit else ())
            self.assertEqual(y.data, str(bit)*32)

    def test_exterior(self):
        for n in (0, 1, 4):
            a, b = (lib.layout(str(bit)*5, n) for bit in (0, 1))
            self.assertEqual(a.start, b.start)
            self.assertEqual(a.left, b.left)
            self.assertEqual(len(a.left), 8370)
            for i in range(a.start-60, a.start):
                self.assertEqual(a[i], lib.reference(1, i))
            origin = 13+36*n
            changes = {i+a.start for i, (u, v) in enumerate(
                zip(a.data, b.data, strict=True)) if u != v}
            self.assertEqual(changes, set(range(origin+2, origin+7)))
            self.assertEqual(a.right, "0")

    @skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_whole_table(self):
        for values in product(range(2), repeat=5):
            b, g, h, d, low = values
            bit = 1-b if g or h else (b if low else (1-d)*(1-b))
            for n in (0, 2):
                y = lib.replay("".join(map(str, values)), n, 25, east="0010111001010")
                self.assertEqual(y.marks, tuple(35+36*n+18*i for i in range(25)))
                self.assertEqual(y.alarms, y.marks if bit else ())
                self.assertEqual(y.data, str(bit)*25)
                self.assertEqual(y.contact, bit)

    @skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_flight(self):
        for t in range(8, 51):
            for inputs, bit in (("00000", 1), ("10000", 0)):
                y = lib.replay(inputs, 1, 7, change=t)
                expected = tuple(71+18*i for i in range(7))
                self.assertEqual(y.alarms, expected if not bit else ())
                self.assertEqual(y.data, str(1-bit)*7)

    @skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_across_period(self):
        y = lib.replay("00000", 70, 240)
        self.assertEqual(y.alarms, tuple(2555+18*i for i in range(240)))


if __name__ == "__main__":
    main()
