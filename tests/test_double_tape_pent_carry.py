"""An emitted data bit controls subsequent physical commands and detector hits."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.carry.double_tape_pent_carry import EDIT, INTERVAL, cycle, watch
from research.general.orbits.orbits import EXE


class Limits(unittest.TestCase):
    def test_range(self):
        for n, strike in ((0, None), (1, 1), (3, -1)):
            with self.assertRaises(ValueError):
                cycle(n, strike=strike)
        with self.assertRaises(ValueError):
            watch([(1, 2, 9, 0)], edit=(0, 1))


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Repeated(unittest.TestCase):
    def test_cycle(self):
        p, data, _ = cycle(6)
        self.assertEqual(p.m, 4)
        self.assertEqual(p.ticks, tuple(INTERVAL*i for i in range(7)))
        hits = set(p.hits())
        self.assertEqual(hits, {t for i, t in enumerate(p.ticks) if i % 3 != 2})
        self.assertEqual([a.updated for a in data], [3, 0, 3]*2)
        for k in range(2):
            z, other, flip = cycle(6, strike=k)
            self.assertEqual(z.row, p.row)
            self.assertEqual(flip, (EDIT[0]+3*INTERVAL*k, EDIT[1]))
            self.assertEqual(hits ^ set(z.hits(flip=flip)), set(z.ticks[3*k+1:]))
            for i, (a, b) in enumerate(zip(data, other)):
                self.assertEqual(a.source, b.source)
                self.assertEqual(a.command != b.command, i > 3*k)
                self.assertEqual(a.updated != b.updated, i >= 3*k)

    def test_single(self):
        a, rows, _ = cycle(3)
        b, alt, _ = cycle(3, initial=1)
        self.assertEqual([a.row.start+i for i, (x, y) in enumerate(
            zip(a.row.data, b.row.data)) if x != y], [-2])
        self.assertEqual([r.updated for r in alt], [3-r.updated for r in rows])
        self.assertEqual(set(a.hits()) ^ set(b.hits()), set(a.ticks))

    def test_reset(self):
        blocks = [(0, 2, 1, 0), (0, 2, 41, 1), (4, 4, 3, 1), (2, 2, 87, 1)]
        p, a, _ = watch(blocks, full=True)
        z, b, flip = watch(blocks, full=True, edit=(0, 4))
        self.assertEqual(p.row, z.row)
        self.assertEqual(set(p.hits()) ^ set(z.hits(flip=flip)), set(p.ticks[1:3]))
        self.assertEqual([r.command != s.command for r, s in zip(a, b)],
                         [False, True, True, False])
        self.assertEqual(a[3], b[3])


if __name__ == "__main__":
    unittest.main()
