import itertools
import unittest

from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import compare, literal, pair, tags, tree
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, State, count, send


class DepthTests(unittest.TestCase):
    def test_decoding(self):
        for i in range(6):
            x = tree(i)
            self.assertEqual(len(x), 5**(i+1)-1)
            self.assertEqual(x.count('3'), 4*5**i)
            self.assertEqual(count(tags(x)+'0000'), State(0, tuple(map(int, x))))
            if i:
                self.assertEqual(send(0, tuple(map(int, x))),
                                 State(0, tuple(map(int, tree(i-1)))))

    def test_compare(self):
        for i, j in itertools.product(range(5), repeat=2):
            end = i in (j, j+1)
            self.assertEqual(compare(i, j), end)
            for xy in (False, True):
                runs = list(literal(pair(i, j, xy), min(i, j)+6))
                _, last, s = runs[-1]
                self.assertEqual(not last, end)
                if not end:
                    self.assertTrue(s.ones)
                    self.assertEqual(s.write, 4)
                    self.assertNotIn(3, s.ones)

    def test_commands(self):
        for i, j, xy in itertools.product(range(3), range(3), (False, True)):
            w = pair(i, j, xy)
            runs = dict((t, u) for t, u, _ in literal(w, 7))
            for t, (_, tape) in enumerate(SOURCE.states(w, max(runs))):
                if t in runs:
                    self.assertEqual(runs.pop(t), tape)
            self.assertFalse(runs)
