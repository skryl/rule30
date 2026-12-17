import unittest

from research.forward_loom.bend.forward_loom_bend import READS, install, replay
from research.general.orbits.orbits import sample


class BendTests(unittest.TestCase):
    def test_literal_switch(self):
        for n in (0, 1, 13, 30):
            x, y = (install(n, b) for b in (0, 1))
            self.assertEqual((x.left, x.right, x.start), (y.left, y.right, y.start))
            self.assertEqual((len(x.left), len(x.right), len(x.data)),
                             (85, 26, 78*(n+2)+33))
            self.assertEqual([x.start+i for i, v in enumerate(x.data) if v != y.data[i]],
                             [10*(n+2)+2])

    def test_passes(self):
        for n in (0, 2, 7):
            for b in (0, 1):
                r = replay(n, b, controls=True, scalar=n == 0, extra=90)
                self.assertEqual(r.first, 68*(n+2)+29 if b else None)
                self.assertEqual(r.samples, "000111" if b else "111000")
                self.assertEqual([observed for _, _, observed in r.controls], [not b]*3)

    def test_two_active_phases(self):
        for n in (0, 3):
            t = 68*(n+2)+9
            for label in (0, 1):
                x = install(n, 1, label=label)
                _, bits = sample(x, [(t+dt, i, 1) for dt, i in READS])
                self.assertEqual("".join(bits), "111000" if label else "000111")
                # Separate single-bit changes to each of the two western writes.
                for offset, site in ((6, -4), (16, -8)):
                    _, (seen,) = sample(x, [(t+offset+4, site+4, 1)], flip=(t+offset, site))
                    self.assertEqual(int(seen), label ^ int(offset == 6))

    def test_bad_input(self):
        for n, bit in ((-1, 0), (0, 3), (2.5, 1)):
            with self.assertRaises(ValueError):
                install(n, bit)
        with self.assertRaises(ValueError):
            install(1, 0, label=1)
