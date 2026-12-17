import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_sixteen_bank.hidden_tile_holly_sixteen_bank import LETTERS, PERIOD, counter, matches, program, replay
from research.hidden_tile.holly_sixteen_ten.hidden_tile_holly_sixteen_ten import BEAT, turn
from research.general.orbits.orbits import EXE


class SixteenBankTests(unittest.TestCase):
    def test_scripts(self):
        self.assertEqual(program(counter("+-=")), ("", "", "1011", "", "", "11", "", "", "011"))
        with self.assertRaises(ValueError):
            program([])
        with self.assertRaises(ValueError):
            program(["0"])
        with self.assertRaises(ValueError):
            counter("1")
        with self.assertRaises(ValueError):
            turn(first_spin=1089882)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_twenty_cases(self):
        for a in LETTERS:
            for w, active, result in (("", "", ""), ("011", "1", a),
                                      ("01011", "011", "11"), ("1011", "11", "1"+a)):
                with self.subTest(a=a, w=w):
                    _, path, _, _ = replay(w, (a,), 3, right="0111001")
                    self.assertEqual(path[2:], (active, result))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_alternating(self):
        _, path, bits, healthy = replay("011", counter("+-"), 9, full=True)
        self.assertEqual(path[::3], ("011", "1011", "111", "1011"))
        self.assertEqual(bits, "010")
        self.assertEqual(healthy[:3*PERIOD], healthy[6*PERIOD:])
        self.assertEqual(matches(healthy), ())
        _, path, bits, fault = replay("1011", counter("+-"), 9, full=True)
        self.assertEqual(path[3:], ("11011", "1011", "011", "11", "1", "", ""))
        self.assertEqual(bits, "1··")
        self.assertEqual(matches(fault), (8*PERIOD+653,))
        changes = [t for t, (a, b) in enumerate(zip(healthy, fault, strict=True)) if a != b]
        self.assertEqual(changes, [8*PERIOD+BEAT])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_delay(self):
        _, _, low, healthy = replay("011", counter("=+-"), 12, full=True)
        _, _, high, fault = replay("1011", counter("=+-"), 12, full=True)
        self.assertEqual(low, "0010")
        self.assertEqual(high, "11··")
        self.assertEqual(healthy[:3*PERIOD], healthy[9*PERIOD:])
        self.assertEqual(matches(fault), (11*PERIOD+653,))
        changes = [t for t, (a, b) in enumerate(zip(healthy, fault, strict=True)) if a != b]
        self.assertEqual(changes, [39789+107447])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_underflow(self):
        _, path, bits, trace = replay("011", counter("-"), 6, full=True)
        self.assertEqual(path, ("011", "11", "1", "11", "1", "", ""))
        self.assertEqual(bits, "0·")
        self.assertEqual(matches(trace), (5*PERIOD+653,))


if __name__ == "__main__":
    unittest.main()
