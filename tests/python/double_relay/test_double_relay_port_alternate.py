"""Test the alternating selector, both payloads and a terminal release."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.port_alternate.double_relay_port_alternate import HEAD, cycle, highs, install, program, replay, source
from research.double_relay.port_serial.double_relay_port_serial import letters
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class Local(unittest.TestCase):
    def test_family(self):
        for w in list(words(4))[1:]:
            for v in (s+"1" for s in words(3)):
                if (w+v)[len(v)-1] == "1":
                    with self.assertRaises(ValueError):
                        cycle(w, v)
                    continue
                steps = cycle(w, v)
                size = len(steps)
                self.assertEqual(size, len(w)+len(v)+2)
                for bit in (0, 1):
                    q = 1+bit
                    tape = [word for _, word in source(w, v).states(str(bit)+"1", 4*size)]
                    self.assertEqual(len(tape), 4*size+1)
                    for i in range(4*size):
                        self.assertEqual(HEAD[q], tape[i][0])
                        if i % size == 0:
                            b = bit ^ ((i//size) % 2)
                            self.assertEqual(tape[i], str(b)+"1")
                            self.assertEqual(tape[i+2], w*b+v)
                            self.assertEqual(tape[i+size-1], "1" if b else "011")
                        q = steps[i % size][q]

    def test_immutable(self):
        steps = program("00", "1", 16)
        self.assertEqual(steps[1:6]*3, steps[1:])
        self.assertEqual(source("00", "1").rules, ("00", "1", "0011", "", "01"))
        self.assertTrue(all(p.period == 6566 for p in steps))
        for w, v in (("", "1"), ("0", "0"), ("1", "1"), ("11", "01")):
            with self.assertRaises(ValueError):
                source(w, v)
        with self.assertRaises(ValueError):
            replay("00", "1", 12, edit=3)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_both_live(self):
        x, y = (install("00", "1", 12, b).row for b in range(2))
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data, strict=True))
                          if a != b], [-2])
        high = replay("00", "1", 12)
        low = replay("00", "1", 12, 0)
        self.assertEqual(letters(high), tuple("110010110011"))
        self.assertEqual(letters(low), tuple("011001100101"))
        self.assertEqual(highs(high), (1118, 7684, 27382, 40514, 47080, 66778, 73344))
        self.assertEqual(highs(low), (7684, 14250, 33948, 40514, 60212, 73344))
        self.assertEqual(highs(high)[2]-highs(high)[1], 3*6566)
        self.assertEqual(highs(high)[4]-highs(high)[3], 6566)
        self.assertEqual(high.pin[::5], (1, 0, 1))
        self.assertEqual(low.pin[::5], (0, 1, 0))

        changed = replay("00", "1", 12, edit=6)
        self.assertEqual(high.written[:6], changed.written[:6])
        self.assertEqual(high.events[:5], changed.events[:5])
        self.assertEqual(low.events[5:], changed.events[5:])
        self.assertEqual(changed.pin[::5], (1, 1, 0))
        self.assertEqual(highs(changed), (1118, 7684, 27382, 33948, 40514, 60212, 73344))

    def test_terminal(self):
        cut = replay("00", "1", 8, edit=5)
        self.assertEqual(letters(cut), (*"11000", None, None, None))
        self.assertEqual(cut.written[4:6], (178, 26))
        self.assertEqual(cut.events[5:], ((33948, 0), (40514, 0), (47080, 0)))
        with self.assertRaises(ValueError):
            replay("00", "1", 6, 0, edit=5)

    def test_nonuniform(self):
        self.assertEqual(letters(replay("101", "01", 7)), tuple("1110101"))
        self.assertEqual(letters(replay("101", "01", 7, 0)), tuple("0101000"))


if __name__ == "__main__":
    unittest.main()
