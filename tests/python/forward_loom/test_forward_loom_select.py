import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.lift.forward_loom_lift import lift
from research.forward_loom.phase.forward_loom_phase import boundary
from research.forward_loom.select.forward_loom_select import limit, plan, raw, total
from research.general.sparse_tag.sparse_tag import D, E, U, source

TOKENS = {"U": U, "D": D, "E": E}


def stream(line):
    return "".join(TOKENS[c] for c in line)


class SelectTest(unittest.TestCase):
    def test_contact(self):
        for d, n in product(range(3), range(4)):
            for letters in product("UDE", repeat=n):
                xs = "".join(letters)
                pos = raw(d, xs, 1)
                neg = raw(d, xs, 0)
                depth, interior, i, age = plan(pos)
                self.assertEqual(plan(pos), plan(neg))
                self.assertEqual((depth, interior), (d, xs))
                gap = 4194288 << (42*(3*(1 << d)-1))
                self.assertEqual(launch(0, pos)-launch(0, neg), gap)
                for b, w in enumerate([neg, pos]):
                    path = source(w)
                    self.assertEqual(path.mark is not None, total(xs, b) != limit(n))
                    if path.mark is not None:
                        self.assertGreater(path.mark, i)
                    key = launch(0, w)+age
                    for r in range(d, -1, -1):
                        j = 2*len(w)-14*(1 << r)*(n+4)
                        v = stream(lift(r, "DD"+"DU"[b]+xs+"E"))
                        self.assertIn((j, 0, v), path.rounds)
                        self.assertLess(launch(3*j, v), key)
                    self.assertEqual(boundary(key), bool(b))
                    if b:
                        self.assertEqual(key, launch(3*i, U+stream(xs+"EDD")))
                    else:
                        v = D+stream(xs+"ED")
                        self.assertLess(launch(3*(i-6), "100000"+v), key)
                        self.assertLess(key, launch(3*(i-5), "00000"+v+D))

    def test_opposite(self):
        for m, n, b in product(range(6), range(6), range(2)):
            x = "U"*m+"D"+"U"*n
            h = total(x, b)-limit(len(x))
            self.assertEqual(h != 0, m+2*b != n+1)
            if m == n+1:
                self.assertEqual(h, 4*b)
            if n == m+1:
                self.assertEqual(h, 4*(1-b))
