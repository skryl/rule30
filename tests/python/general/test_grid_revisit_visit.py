import unittest

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.orbits.orbits import EXE


class VisitTest(unittest.TestCase):
    def test_independent_finite_inputs(self):
        for i in [0, 1, 9]:
            n = visit.port(i)
            east = visit.input(i, 0, 0, 0).data[-n:]
            for q in range(4):
                for b in (0, 1):
                    for a in (0, 1, 13):
                        row = visit.input(i, a, q, b)
                        self.assertEqual((row.left, row.right), ("0", "0"))
                        self.assertEqual(row.start, 1-len(row.data))
                        self.assertEqual(len(row.data), n+6+24*a)
                        self.assertEqual(row.data[-n:], east)
                        self.assertEqual(int(row.data, 2) >> n, visit.side(q, b, a))

    def test_digits(self):
        self.assertEqual(visit.taps(2, 0, 8), (2, 3, 5, 8, 9, 11, 16, 17))
        for q in range(4):
            for b in (0, 1):
                for j, r in enumerate(visit.taps(q, b, 6)):
                    for a in [0, 3, 37]:
                        delta = visit.side(q, b, a) ^ visit.side(q, b, a+(1 << j))
                        self.assertEqual(delta & -delta, 1 << r)
                for a in [0, 1, 63, 119]:
                    x = visit.side(q, b, a)
                    y = visit.feed(x, visit.Z[:12])
                    self.assertEqual(visit.decode(q, b, 6, x), a % 64)
                    self.assertEqual(visit.decode(q, b, 6, y, closing=True), a % 64)

    def check_orbit(self, i, a, q, b, backend):
        _, r = visit.replay(i, a, q, b, d=6, backend=backend)
        self.assertEqual(r.original, a % 64)
        self.assertEqual(len(r.visits), i+1)
        for j, u in enumerate(r.visits):
            self.assertEqual(u.tick, 204+12*j)
            self.assertEqual(u.western, (a+17+j) % 64)
            self.assertEqual(u.zero, int(j == i))
        self.assertEqual(r.after, (a+17+i) % 64)
        return r

    def test_unrestricted_rows(self):
        for q in range(4):
            for b in (0, 1):
                self.check_orbit(q, 47+3*b, q, b, "python")

    def test_high_digit_and_intervention(self):
        for a in range(16):
            i = 4
            r = self.check_orbit(i, a, 2, 0, "python")
            final = (a+17+i) % 16
            self.assertEqual(r.high, final >> 3)
            self.assertEqual(r.rewrite, 1 ^ (((final-1) % 16) >> 3))
            self.assertEqual(r.parity, 1 ^ (final.bit_count() & 1))
            _, trial = visit.replay(i, a, d=6, backend="python", flip=True)
            self.assertEqual(trial.visits, r.visits)
            self.assertEqual(trial.high, r.high)
            self.assertEqual(trial.rewrite, 1 ^ r.rewrite)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast to test the packed runner")
    def test_native(self):
        r = self.check_orbit(83, 130, 2, 0, "auto")
        self.assertEqual(r, self.check_orbit(83, 130, 2, 0, "python"))

    def test_inputs(self):
        for v in [(-1, 0, 2, 0), (0, -1, 2, 0), (0, 0, 4, 0), (0, 0, 0, 2)]:
            with self.assertRaises(ValueError):
                visit.input(*v)
        with self.assertRaises(ValueError):
            visit.taps(0, 0, -1)
        self.assertEqual(visit.replay(0, 29, d=0, backend="python")[1].after, 0)


if __name__ == "__main__":
    unittest.main()
