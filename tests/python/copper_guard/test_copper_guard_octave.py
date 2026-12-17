import unittest

from research.copper_guard.octave.copper_guard_octave import WEST, cap, initial, replay, timed
from research.general.orbits.orbits import first


class OctaveTests(unittest.TestCase):
    def test_quick(self):
        for p in range(8):
            for j in range(128):
                bits = f"{j:07b}" + "00110101"
                row = cap(p, bits)
                pred = timed(row, p, "python")
                hit = first(row, "00", 64, "python", vertical=True)[1]
                self.assertEqual(hit, pred)
                if hit is not None:
                    self.assertLessEqual(hit, 12)

    def test_sharp(self):
        for j in range(4):
            z = 19 + 32*(j & 1) + 128*(j >> 1)
            row = cap(4, f"{z:010b}"[::-1] + "1110110100")
            hit = first(row, "00", 64, vertical=True)[1]
            self.assertEqual(hit, 12 if j != 3 else None)

    def test_replay(self):
        for g in range(16):
            f = min(g, 15-g)
            carrier = 15-f if f < 6 else f
            for j in range(4):
                row = initial(0, g, j & 1, j >> 1, "11000")
                for diagnostic in (False, True):
                    _, v, hit, gates = replay(row, 0, 2, edit=diagnostic)
                    expect = (g >> j & 1) ^ diagnostic
                    self.assertEqual(v, carrier >> j & 1)
                    self.assertEqual(hit, 4252 if expect else None)
                    self.assertEqual(len(gates), 0 if expect else 2)

    def test_layout(self):
        n = 1
        row = initial(n, 6, 1, 0, "111011")
        self.assertEqual(row.start, 1 - 31*(2126 + 35*n))
        self.assertEqual(row.left, WEST)
        self.assertEqual(row.data[-7:], "1110111")
        self.assertEqual((row[934+15*n], row[936+15*n]), (1, 0))
        base = initial(n, 6, 0, 1, "111011", "python")
        diff = [j+row.start for j, (x, y) in enumerate(zip(row.data, base.data)) if x != y]
        self.assertEqual(diff, [934+15*n, 936+15*n])
        self.assertEqual(replay(row, n)[2], 4322)
        self.assertEqual(replay(row, n, edit=True, backend="python")[2], None)
