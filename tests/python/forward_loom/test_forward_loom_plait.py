import unittest

from research.forward_loom.plait.forward_loom_plait import (ANCHOR, T, parse, program, reference, side, trace,
                                 tree)


class PlaitTests(unittest.TestCase):
    def test_raw(self):
        for d in range(6):
            parts = parse(tree(d))
            self.assertEqual("".join(parts), tree(d))
            for right in (False, True):
                for w in set(parts):
                    p = side(w, right)
                    self.assertEqual(len(p), 6)
                    self.assertEqual("".join("3" if key == "rise" else "0"
                                             for key in p if key not in ("blank", "pad")), w)
                    if d:
                        self.assertEqual(p[3], "judge" if right else "write")

    def test_separate_controls(self):
        u = parse(tree(2))
        v = parse(tree(4))
        n = len(u)
        uv = tuple(program(u, v, n))
        uu = tuple(program(u, u, n))
        vv = tuple(program(v, v, n))
        for k in range(n):
            a = 13*k
            self.assertEqual(uv[a:a+6], uu[a:a+6])
            self.assertEqual(uv[a+6:a+12], vv[a+6:a+12])
            self.assertEqual(uv[a+12], "reset")
        self.assertEqual(uv[-2:], ("release", "probe"))

    def test_depth(self):
        for i in range(3):
            for j in range(3):
                q = reference(i, j)
                self.assertEqual(q.paired, max(1, 5**(2*i)-1))
                if i == j:
                    self.assertEqual(q.alarm, T*(13*q.paired+1)+ANCHOR)
                    if i:
                        self.assertEqual(q.emitted, tuple((int(d), int(d)) for d in tree(2*i-1)))
                else:
                    self.assertIsNone(q.alarm)
                    a, b = q.emitted[-1]
                    self.assertNotEqual(a, b)
                    self.assertLessEqual(len(q.emitted), min(q.paired, max(1, 5**(2*j)-1)))

    def test_first_mismatch(self):
        for i in range(1, 4):
            a = parse(tree(2*i))
            b = parse(tree(2*i+1))
            x = trace(a, b, len(a))
            y = trace(b, a, len(a))
            self.assertEqual(x.emitted[-1], (3, 0))
            self.assertEqual(y.emitted[-1], (0, 3))
            self.assertFalse(x.alarm or y.alarm)
            self.assertEqual(len(x.emitted), len(y.emitted))

    def test_clip(self):
        for i in range(1, 4):
            q = reference(i, i, edit=3)
            self.assertEqual(q.edit, 3317490)
            self.assertIsNone(q.alarm)
            self.assertEqual(q.emitted, ((3, 3), (3, 3), (3, 3), (0, 0)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            parse("323")
        for args in ((0, 0, 0), (1, 1, 0), (0, 1, 1), (-1, 0)):
            with self.assertRaises(ValueError):
                reference(*args)


if __name__ == "__main__":
    unittest.main()
