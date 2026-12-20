from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import borrow_toggle_after as lib
from research.general.orbits.orbits import EXE


class After(TestCase):
    def test_local_predicate(self):
        word = ["0"]*lib.SPAN
        word[12:20] = lib.station.SIGN
        word[61:68] = lib.CORE
        word[81:97] = lib.JOIN
        self.assertTrue(lib.fires("".join(word)))
        touched = {0, *range(12, 20), 32, 44, *range(61, 68), *range(81, 97)}
        for i, b in enumerate(word):
            v = word.copy()
            v[i] = str(1-int(b))
            self.assertEqual(lib.fires("".join(v)), i not in touched)
        self.assertTrue(lib.fires("1"*44+lib.write.WORD+"0"*25))

    @skipUnless(EXE.is_file() and lib.PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_alternate(self):
        script = "R1RRFRH0R"
        ref = lib.layout("or", 0, 0, script)
        date, a, b = lib.station.terms("or", 0)
        for x, y in product(range(2), repeat=2):
            row = lib.layout("or", x, y, script)
            self.assertEqual((row.start, row.left, row.right),
                             (-4*date-268-1152*len(script), "01", ref.right))
            changes = {i+ref.start for i, (u, v) in
                       enumerate(zip(ref.data, row.data, strict=True)) if u != v}
            self.assertEqual(changes, {i for i, bit in ((a, x), (b, y)) if bit})
            result = lib.replay("or", x, y, script, extra=101)
            if x or y:
                self.assertEqual(result.first, date)
                self.assertIsNone(result.register)
            else:
                self.assertEqual(result.reports, (197362, 197650))
                self.assertEqual(result.register, "0011100000")

    @skipUnless(EXE.is_file() and lib.PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_less(self):
        for a, b in [(5, 9), (9, 5)]:
            program = lib.write.block(4, a, b, subtract=True)+"R"
            result = lib.replay("or", 0, 0, program, extra=50)
            self.assertEqual(result.reports, (197938,) if a < b else ())


if __name__ == "__main__":
    main()
