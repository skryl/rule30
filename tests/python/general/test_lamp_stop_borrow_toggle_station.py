from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import borrow_toggle_station as lib
from research.general.orbits.orbits import EXE


class Station(TestCase):
    def test_public_dates(self):
        self.assertEqual(lib.terms("or", 0), (196609, -196602, -196601))
        self.assertEqual(lib.terms("nand", 0), (589825, -589818, -589817))
        self.assertEqual(lib.SITE, -196607)
        for mode, k in product(("or", "nand"), range(3)):
            t, x, y = lib.terms(mode, k, True)
            self.assertEqual((t % 20, x+t, y+t), (9, 7, 8))

    def test_detector(self):
        word = "0"*12+lib.SIGN+"0"*13
        self.assertTrue(lib.fires(word))
        for i in range(33):
            changed = word[:i]+str(1-int(word[i]))+word[i+1:]
            self.assertEqual(lib.fires(changed), i not in (0, *range(12, 20), 32))

    @skipUnless(EXE.is_file() and lib.PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_or(self):
        ref = lib.layout("or", 0, 0)
        date, a, b = lib.terms("or", 0)
        for x, y in product(range(2), repeat=2):
            row = lib.layout("or", x, y)
            self.assertEqual((row.start, row.left, row.right),
                             (-4*date, "01", ref.right))
            local = {a: x, b: y}
            changed = {i+ref.start for i, (u, v) in enumerate(zip(ref.data, row.data, strict=True))
                       if u != v}
            self.assertEqual(changed, {j for j, bit in local.items() if bit})
            result = lib.replay("or", x, y)
            self.assertEqual(result.first, date if x or y else None)
            if not (x or y):
                self.assertEqual(result.last, "1"*34)
        self.assertEqual(lib.replay("or", 0, 0, flip=True).first, date)


if __name__ == "__main__":
    main()
