import unittest

from research.compass_bell.seven_dot.compass_bell_aperture_seven_dot import dot, line, replay


class SingleDefect(unittest.TestCase):
    def test_only_one_cell(self):
        for n in (0, 3, 7):
            x = dot(n)
            self.assertEqual(x.start, 15*n+77)
            self.assertEqual(x.data, "0")
            for i in range(-31, x.start+31):
                self.assertEqual(x[i], line(0, i) ^ (x.start == i))

    def test_front(self):
        for n in (0, 1, 5, 23):
            r = replay(n)
            self.assertEqual(r.first, 1421+70*n)
            self.assertEqual(r.requests, 203+10*n)
            self.assertEqual(r.vetoes, 202+10*n)
            self.assertIsNone(replay(n, untouched=True).first)

    def test_later_flip(self):
        for n, j in ((0, 100), (12, 15)):
            r = replay(n, after=j)
            self.assertEqual(r.first, 1421+70*n+7*j)
            self.assertEqual(r.vetoes, 202+10*n+j)


if __name__ == "__main__":
    unittest.main()
