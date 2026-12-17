import unittest
from itertools import product

from research.watch_head_canal.dilation.watch_head_canal_dilation import (
    PERIOD, decode, delta, fields, plan, raw, read, reference, tape, verify,
)
from research.watch_head_canal.octet.watch_head_canal_octet import APPEND, DOWN, UP


def sweep(w):
    return tuple(bit for i, p in enumerate(w) if p for bit in APPEND.get(i % 14, ()))


class DilationTest(unittest.TestCase):
    def test_whole_families(self):
        verify(0, 0)
        verify(0, 3)
        verify(1, 2)

    def test_common_orbit(self):
        ns = [plan(1, xs) for xs in product((0, 1), repeat=2)]
        self.assertEqual([a.command for a in ns], [4959, 5029, 5029, 5099])
        self.assertEqual([a.period.bit_length()-1 for a in ns], [448, 238, 238, 28])
        self.assertEqual([a.shift.bit_length() for a in ns], [9940, 9730, 9730, 0])
        self.assertEqual(len({a.point for a in ns}), 1)
        self.assertEqual(len({a.stamp-a.contact for a in ns}), 1)
        self.assertEqual(len({a.period << (3*a.command+1) for a in ns}), 1)
        self.assertEqual(len({a.stamp for a in ns}), 4)
        self.assertEqual(len({a.contact for a in ns}), 4)
        self.assertEqual(ns[-1].stamp, reference(1, 2).stamp)
        for x in ns:
            for y in ns:
                if x.command < y.command:
                    self.assertLess(x.contact, y.contact)
                    self.assertLess(x.stamp, y.stamp)

    def test_literal_modes(self):
        for xs in product((0, 1), repeat=4):
            lead, spare = fields(xs)
            self.assertEqual(sweep(spare), ())
            self.assertEqual(len(lead)+len(spare), 1120)
            self.assertEqual(read(4, lead), xs)
            out = sweep(lead)
            self.assertEqual(out, tuple(bit for x in xs
                for bit in ((UP+DOWN)*10 if x else DOWN*10)))
            self.assertEqual(sweep(out), DOWN*40)
            self.assertEqual(sweep(tape(xs, raw(1))), out+sweep(raw(1)))

    def test_long_modes(self):
        xs = (0, 1, 1)*3
        self.assertEqual(delta(1, xs) % 11, 0)
        a = plan(1, xs)
        self.assertEqual(decode(1, len(xs), a.stamp), xs)
        self.assertEqual(a.period, PERIOD << 630)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            fields((1, 2))
        with self.assertRaises(ValueError):
            delta(-1, ())
        with self.assertRaises(ValueError):
            decode(1, 2, reference(1, 2).stamp+1)


if __name__ == "__main__":
    unittest.main()
