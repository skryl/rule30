"""Independent spatial inverse vs temporal SIMD inverse."""
from random import Random
from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE, rewind


def spatial(commands, terminal, width, *, drive_east=False):
    row = [int(terminal[i % len(terminal)]) for i in range(width)]
    neighbor = []
    if drive_east:
        east = [0]*(len(commands)+1)
        for drive in commands:
            neighbor.append(east[0])
            east = [a ^ (b | c) for a, b, c in zip([int(drive)]+east, east, east[1:])]
    for drive in reversed(commands):
        out = [int(drive)]
        right = neighbor.pop() if drive_east else 0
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

    def test_driven(self):
        gen = Random(762)
        backends = ("auto", "scalar", "python") if EXE.is_file() else ("python",)
        for n in (0, 1, 2, 17, 63, 64, 65, 127, 128, 255, 256, 511, 512, 513, 1025):
            drive = "".join(gen.choices("01", k=n))
            terminal = "".join(gen.choices("01", k=17))
            expected = spatial(drive, terminal, n+37, drive_east=True)
            for backend in backends:
                self.assertEqual(rewind(drive, terminal, n+37, backend, drive_east=True),
                                 expected)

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

    @skipUnless(EXE.is_file(), "build orbit_fast to compare moving inverse strips")
    def test_moving(self):
        from research.general.orbits.orbits import rewind_moving
        gen = Random(1691)
        for n in (0, 1, 2, 63, 64, 65, 127, 128, 255, 256, 511, 512, 513, 1025):
            west, east = ("".join(gen.choices("01", k=n)) for _ in range(2))
            terminal = "".join(gen.choices("01", k=19))
            width = n + 17
            row = [int(terminal[j % len(terminal)]) for j in range(width+1)]
            for i in reversed(range(n)):
                layer = [int(east[i]), int(west[i])]
                for cell in row[:-2]:
                    layer.append(cell ^ (layer[-1] | layer[-2]))
                row = layer
            expected = "".join(map(str, row[:0:-1]))
            for backend in ("auto", "scalar"):
                self.assertEqual(rewind_moving(west, east, terminal, width, backend),
                                 expected)
        self.assertEqual(rewind_moving("", "", "0", 0), "")
        self.assertEqual(rewind_moving("10", "11", "0", 1), "1")
        for args in (("1", "10", "1", 4), ("0", "x", "1", 3), ("", "", "", 0)):
            with self.assertRaises(ValueError):
                rewind_moving(*args)
