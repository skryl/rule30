import unittest
from itertools import product
from unittest.mock import patch

from research.two.expand.two_expand import (EXAMPLE, Instruction, State, alarm, arrivals, decode,
                        evolve, number, start, table, tick)


class Expand(unittest.TestCase):
    def test_blocks(self):
        for kind, x, y, k in product(
                ("incX", "incY", "decX", "decY", "halt"), range(5), range(5), range(4)):
            p = (Instruction(kind, 1, 2), Instruction("halt"), Instruction("halt"))
            a = table(p)
            s = State(0, x, y)
            pc, n = 0, number(x, y, k)
            self.assertEqual(decode(n), (x, y, k))
            for _ in range(3):
                if a[pc].kind == "halt":
                    break
                pc, m = tick(a, pc, n)
                self.assertTrue(3*n <= 2*m <= 4*n)
                n = m
                if pc % 4 == 0:
                    break
            self.assertEqual(pc % 4, 0)
            u, v, w = decode(n)
            self.assertEqual(w, k+int(kind.startswith("dec")))
            self.assertEqual(State(pc//4, u, v), s.step(p))

    def test_local(self):
        for kind, n in product(("incX", "incY", "decX", "decY"), range(1, 25)):
            p = (Instruction(kind, 1, 2), Instruction("halt"), Instruction("halt"))
            a = table(p)
            pc, m = tick(a, 0, n)
            row = start(0, n)
            for t in range(4*m+1):
                self.assertLessEqual(len(row), 3)
                self.assertEqual(row[0].control[1], t % 24)
                self.assertEqual(row[(t+4)//5].mirror, t % 5)
                self.assertEqual(row[0].pulse is not None, t in (4*n, 4*m))
                self.assertEqual(alarm(a, row), t == 4*m and pc % 4 == 0)
                if 4*n <= t <= 5*n:
                    self.assertIsNotNone(row[t-4*n].pulse)
                if t > 5*n:
                    delay = t-5*n
                    draw = (delay if 2*m == 3*n else
                            3*delay//5 if 3*m == 5*n else delay//3)
                    self.assertIsNotNone(row[n-draw].pulse)
                row = evolve(a, row)

    def test_unassisted(self):
        with patch("research.two.expand.two_expand.tick", side_effect=AssertionError), \
                patch("research.two.expand.two_expand.decode", side_effect=AssertionError), \
                patch.object(State, "step", side_effect=AssertionError):
            data = list(arrivals(EXAMPLE, State(0, 2, 1), 100))
        self.assertEqual([r[0] for r in data],
                         [48, 72, 120, 240, 360, 540, 900, 1800, 2700,
                          5400, 8100, 13500, 22500])
        self.assertEqual(data[-1], (22500, 12, True))
        self.assertFalse(any(z for _, _, z in data[:-1]))
        self.assertEqual(list(arrivals((Instruction("halt"),), State(0, 0, 0), 2)),
                         [(4, 0, True)])

    def test_reject(self):
        with self.assertRaises(ValueError):
            table((Instruction("decX", 1, 1),))
        for n in (-1, 0, 7, 77):
            with self.assertRaises(ValueError):
                decode(n)
        with self.assertRaises(ValueError):
            number(0, -1)
