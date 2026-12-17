"""Exhaustive short appendant checks and direct physical interventions."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.port_serial.double_relay_port_serial import HEAD, PERIOD, cycle, install, letters, program, replay, source
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class Local(unittest.TestCase):
    def test_appendants(self):
        for w in list(words(4))[1:]:
            for v in (u+"1" for u in words(3)):
                script = cycle(w, v)
                self.assertEqual(len(script), len(w)+len(v)+2)
                for bit in (0, 1):
                    q = 1+bit
                    expected = [s[:1] or None for _, s in source(w, v).states(
                        str(bit)+"1", 2*len(script))]
                    expected.extend([None]*(1+2*len(script)-len(expected)))
                    observed = [HEAD[q]]
                    for cmd in script*2:
                        q = cmd[q]
                        observed.append(HEAD[q])
                    self.assertEqual(observed, expected)
                    self.assertEqual(observed[2:2+len(w)*bit+len(v)], list(w*bit+v))

    def test_program(self):
        steps = program("01", "001", 15)
        self.assertEqual(steps[1:8], steps[8:])
        self.assertTrue(all(p.period == PERIOD for p in steps))
        for w, v in (("", "1"), ("1", ""), ("1", "10"), ("a", "1")):
            with self.assertRaises(ValueError):
                source(w, v)
        with self.assertRaises(ValueError):
            replay("1", "1", 3, edit=2)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_single_input(self):
        x, y = (install("101", "01", 7, b).row for b in range(2))
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data, strict=True))
                          if a != b], [-2])
        brief = replay("101", "01", 7, 0)
        full = replay("101", "01", 7)
        self.assertEqual(letters(brief), (*"0101", None, None, None))
        self.assertEqual(letters(full), tuple("1110101"))
        self.assertEqual(tuple(t for t, q in brief.events if not q), (27382, 33948, 40514))
        self.assertEqual((brief.written[0], full.written[0]), (50, 178))

    def test_generated_switch(self):
        normal = replay("10", "1", 9)
        altered = replay("10", "1", 9, edit=6)
        self.assertEqual(normal.events[:5], altered.events[:5])
        self.assertEqual(normal.written[:6], altered.written[:6])
        self.assertEqual((normal.pin[5], altered.pin[5]), (1, 0))
        self.assertEqual(letters(normal), tuple("111011110"))
        self.assertEqual(letters(altered), (*"11101011", None))
        self.assertEqual(altered.events[-1], (53646, 0))

    def test_interior_digit(self):
        x = replay("10", "01", 7)
        y = replay("10", "01", 7, edit=4)
        self.assertEqual(x.events[:3], y.events[:3])
        self.assertEqual(x.events[4:], y.events[4:])
        self.assertEqual(x.written, y.written)
        self.assertEqual((letters(x)[3], letters(y)[3]), ("0", "1"))


if __name__ == "__main__":
    unittest.main()
