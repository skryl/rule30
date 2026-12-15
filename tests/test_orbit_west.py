"""Independent spatial inverse vs temporal SIMD inverse."""
from random import Random
from unittest import TestCase, skipUnless

from orbits import EXE, rewind


def spatial(commands, terminal, width):
    row = [int(terminal[i % len(terminal)]) for i in range(width)]
    for drive in reversed(commands):
        out = [int(drive)]
        right = 0
        for cell in row[:-1]:
            out.append(cell ^ (out[-1] | right))
            right = out[-2]
        row = out
    return "".join(map(str, reversed(row)))


class TestWest(TestCase):
    def test_edges(self):
        for backend in ("auto", "python"):
            self.assertEqual(rewind("", "100", 6, backend), "001001")
            self.assertEqual(rewind("001", "1", 0, backend), "")
        for args in (("x", "1", 1), ("1", "", 0), ("", "a", 1), ("0", "1", -1)):
            with self.assertRaises(ValueError):
                rewind(*args)

    @skipUnless(EXE.is_file(), "build orbit_fast to compare packed kernels")
    def test_boundaries(self):
        gen = Random(580)
        for n in (0, 1, 31, 63, 64, 65, 127, 255, 256, 257, 511, 512, 513, 1024):
            commands = "".join(gen.choices("01", k=n))
            terminal = "".join(gen.choices("01", k=138))
            width = n + 73
            expected = spatial(commands, terminal, width)
            for backend in ("auto", "scalar", "python"):
                self.assertEqual(rewind(commands, terminal, width, backend), expected)
