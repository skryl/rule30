import unittest

from research.drum.pitch_logic_intake_fork.drum_pitch_logic_intake_fork import dates, digit, install, replay
from research.general.orbits.orbits import EXE


class ForkTests(unittest.TestCase):
    def test_candidate_spacing_and_parity(self):
        self.assertEqual(dates(1, 2), ((0, 9, 87), (0, 6, 63)))
        for p in (0, 1, 9, 93):
            a, b = dates(p, 18)
            self.assertTrue(all(x+2 <= y for x, y in zip(a, b[1:])))
            self.assertTrue(all(x+3 <= y for x, y in zip(b[1:], a[1:])))
            for w, path in enumerate((a, b)):
                self.assertTrue(all(y == p+9*x+digit(w ^ (n & 1))
                                    for n, (x, y) in enumerate(zip(path, path[1:]))))

    def test_only_one_initial_bit(self):
        x, control = install(0)
        y, alt = install(1)
        self.assertEqual((x.start, control), (y.start, alt))
        self.assertEqual([x.start+i for i, t in enumerate(zip(x.data, y.data)) if t[0] != t[1]], [15])
        self.assertEqual((x[54], y[54]), (1, 1))

    def test_root_chooses_destination(self):
        for a in range(2):
            _, h = replay(a)
            self.assertEqual([i for i, s in enumerate(h) if s.front], [0, 1+digit(a)])
            self.assertEqual(h[0].data.index("1"), digit(a))
            self.assertEqual(h[1+digit(a)].data.index("1"), digit(1-a))
            self.assertTrue(all(s.reports == "0"*9 for s in h))
            for u, v in zip(h, h[1:]):
                self.assertEqual(v.rear, u.front ^ u.rear)

    def test_both_outlets_have_single_cell_control(self):
        for a in range(2):
            for w in range(2):
                for v in (0, 1):
                    k = digit(w)
                    _, h = replay(a, right="1101", write=(0, k, v))
                    self.assertEqual(int(h[0].data[k]), int(a == w))
                    self.assertEqual(h[1+k].front, v)
                    self.assertEqual(h[1+digit(1-w)].front, 1-v)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar_zero_offset(self):
        x = replay(1, 0)
        y = replay(1, 0, backend="scalar", right="1011")
        self.assertEqual(x[1], y[1])
        self.assertEqual([i for i, s in enumerate(x[1]) if s.front], [0, 5])

    def test_invalid(self):
        for p, n in ((0, 0), (-1, 4)):
            with self.assertRaises(ValueError):
                dates(p, n)
        with self.assertRaises(ValueError):
            replay(2)
        for w in ((0, 2, 1), (6, 8, 1), (0, 5, 2)):
            with self.assertRaises(ValueError):
                replay(0, write=w)


if __name__ == "__main__":
    unittest.main()
