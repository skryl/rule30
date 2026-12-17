"""Raw single-cell return lines, including separate release interventions."""

from unittest import TestCase

from research.quad.echo.quad_echo import Line, replay, seed, selector
from research.quad.choice.quad_choice import STRIDE


class EchoTests(TestCase):
    def test_local_defect(self):
        plain = seed(0, False)
        self.assertEqual(len(plain.left), 213118)
        for m in (0, 1, 9, 23):
            row = seed(m, True)
            edge = -m*STRIDE
            self.assertNotEqual(row.data[:STRIDE], plain.data[:STRIDE] if m == 0
                                else seed(m, False).data[:STRIDE])
            for i in range(edge-3*STRIDE, 45, 37):
                if not edge-2753 <= i < edge:
                    self.assertEqual(row[i], plain[i])

    def test_line(self):
        for p, d in ((3, 1), (5, 2), (25, 3), (10, 1), (12, 11)):
            line = Line(p, d)
            points = list(line.walk(100))
            for i, (t, x) in enumerate(points):
                self.assertEqual((t, x), line.point(i))
                if i:
                    u, y = points[i-1]
                    self.assertLess(0, y-x)
                    self.assertLess(y-x, t-u)
                if not i % d:
                    self.assertEqual(line.index(i), p*(i//d))

    def test_return(self):
        for p, d, m in ((3, 1, 0), (2, 1, 1), (3, 2, 5), (5, 2, 4)):
            line = Line(p, d)
            _, count, point = replay(m, line)
            self.assertEqual(count, m+1)
            self.assertEqual(point, line.point(m))
            if m >= d:
                a, b = selector(m)
                self.assertLess(0, b-point[1])
                self.assertLess(b-point[1], point[0]-a)
        self.assertIsNone(replay(3, Line(5, 2), False)[2])

    def test_one_cell(self):
        line = Line(5, 2)
        self.assertIsNone(replay(2, line, True, flip=True)[2])
        self.assertEqual(replay(2, line, False, flip=True)[2], line.point(2))

    def test_reference(self):
        line = Line(2, 1)
        self.assertEqual(replay(1, line, backend='python')[2], line.point(1))

    def test_invalid(self):
        for p, d in ((1, 0), (2, 2), (3, 5)):
            with self.assertRaises(ValueError):
                Line(p, d)
        with self.assertRaises(ValueError):
            replay(1, Line(5, 2), flip=True)
        with self.assertRaises(ValueError):
            seed(-1, True)
