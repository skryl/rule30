import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.books.forward_loom_books import limit, total
from research.forward_loom.lift.forward_loom_lift import decode, lift, plan, raw
from research.forward_loom.phase.forward_loom_phase import GAP, boundary
from research.general.sparse_tag.sparse_tag import D, E, PROGRAM, U, source

TOKENS = {"U": U, "D": D, "E": E}


def stream(line):
    return "".join(TOKENS[c] for c in line)


class LiftTest(unittest.TestCase):
    def test_pairing(self):
        for n in range(5):
            for v in product("UDE", repeat=n):
                line = "".join(v)
                x = stream(lift(1, line))
                self.assertEqual(list(PROGRAM.states(x, len(x)))[-1], (0, stream(line)))

    def test_physical_schedule(self):
        for d, n in product(range(4), range(4)):
            for letters in product("UDE", repeat=n):
                xs = "".join(letters)
                pos = raw(d, xs, 1)
                neg = raw(d, xs, 0)
                depth, interior, i, age = plan(pos)
                self.assertEqual(plan(pos), plan(neg))
                self.assertEqual((depth, interior), (d, xs))
                self.assertEqual(launch(0, pos)-launch(0, neg), GAP << (42*((1 << d)-1)))
                for b, w in enumerate([neg, pos]):
                    path = source(w)
                    self.assertEqual(path.mark is not None, total(xs, b) != limit(n))
                    for r in range(d, -1, -1):
                        j = 2*len(w)-14*(1 << r)*(n+2)
                        v = stream(lift(r, "DE"[b]+xs+"E"))
                        self.assertIn((j, 0, v), path.rounds)
                        self.assertLess(launch(3*j, v), launch(0, w)+age)
                    key = launch(0, w)+age
                    self.assertEqual(boundary(key), bool(b))
                    if b:
                        self.assertEqual(path.mark, i)
                        self.assertEqual(key, launch(3*i, "1000"+stream(xs+"E")))
                    else:
                        v = stream(xs+"E")
                        self.assertLess(launch(3*(i-2), "100000"+v), key)
                        self.assertLess(key, launch(3*(i-1), "00000"+v+D))

    def test_invalid(self):
        for line in ["", "0", "0"*28]:
            with self.assertRaises(ValueError):
                decode(line)
        with self.assertRaises(ValueError):
            lift(-1, "")
