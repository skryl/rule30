"""Exhaustive polarity tests and local checks of all eight Toffoli rows."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave_wake_write_face as face


class FaceTests(unittest.TestCase):
    def test_tables(self):
        for word in map("".join, product("01", repeat=4)):
            self.assertEqual(len(list(face.orientations(word))), word.count("1") % 2)
        self.assertEqual(tuple(face.orientations("0100")), ((0, 1, 0),))

    def test_invalid(self):
        for x in ("", "10", "1000a", "1002"):
            with self.assertRaises(ValueError):
                tuple(face.orientations(x))

    def test_memory(self):
        taps = 2, 6, 10
        for p, q, c in product(range(2), repeat=3):
            for a, b, z in product(range(2), repeat=3):
                x = [0]*13
                x[2], x[6], x[10] = a ^ p, b ^ q, z ^ c
                x[8] = c ^ (a & b)
                for r in taps:
                    x[r+1] = 1
                y = [0, 0] + [w ^ (u | v) for w, u, v in zip(x, x[1:], x[2:])]
                old, new = face.decode(x, y, taps, (p, q, c))
                self.assertEqual(old, (a, b, z))
                self.assertEqual(new, (a, b, z ^ (a & b)))
                y[4] = x[2]
                with self.assertRaises(AssertionError):
                    face.decode(x, y, taps, (p, q, c))


if __name__ == "__main__":
    unittest.main()
