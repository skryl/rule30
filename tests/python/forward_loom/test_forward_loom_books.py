import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.balance.forward_loom_balance import score
from research.forward_loom.books.forward_loom_books import limit, runs, total
from research.forward_loom.phase.forward_loom_phase import boundary
from research.forward_loom.record.forward_loom_record import schedule
from research.general.sparse_tag.sparse_tag import PROGRAM, source, write


class BooksTest(unittest.TestCase):
    def test_all_frames(self):
        for n in range(6):
            for word in product("UDE", repeat=n):
                xs = "".join(word)
                physical = "".join(w*k for w, k in runs(xs))
                self.assertEqual(physical.count("-"), n)
                self.assertEqual(len(physical)-n, 2*limit(n)+1)
                for b, flag in enumerate("DE"):
                    raw = write(flag+xs+"E")
                    h = total(xs, b)
                    self.assertEqual(h, score(physical, b))
                    marked = source(raw).mark
                    self.assertEqual(h != limit(n), marked is not None)
                    i = len(raw)+3
                    state = list(PROGRAM.states(raw, i))
                    sample = launch(0, raw)+schedule(xs+"E")
                    self.assertEqual(boundary(sample), bool(b))
                    if b:
                        self.assertEqual(marked, i)
                        self.assertEqual(sample, launch(3*i, state[i][1]))
                    else:
                        self.assertLess(launch(3*(i-2), state[i-2][1]), sample)
                        self.assertLess(sample, launch(3*(i-1), state[i-1][1]))

    def test_late_record(self):
        xs = ("UD"*7+"E"+"D"*3)*80
        self.assertEqual(total(xs, 0), limit(len(xs)))
        self.assertNotEqual(total(xs[:-1], 0), limit(len(xs)-1))
        self.assertEqual(total(xs, 1), limit(len(xs))+1)

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            tuple(runs("DUX"))
