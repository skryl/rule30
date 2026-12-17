import unittest
from itertools import product

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.barrier.forward_loom_barrier import replay
from research.forward_loom.offset.forward_loom_offset import raw
from research.forward_loom.posting.forward_loom_posting import schedule
from research.general.sparse_tag.sparse_tag import PROGRAM, source


class BarrierTest(unittest.TestCase):
    def test_boundary(self):
        self.assertEqual(replay("--", 0, 0)[2], [])
        self.assertIn(3887, replay("", 1, 1)[2])

    def test_mark(self):
        count = 0
        for d, m, n, b in product([1, 2], range(3), range(3), range(2)):
            w = raw(d, m, n, b)
            i = source(w).mark
            if i is None:
                continue
            count += 1
            post, head, age = schedule(len(w))
            self.assertGreater(i, head)
            self.assertGreater(head, post)
            phase, v = next(s for j, s in enumerate(PROGRAM.states(w, i)) if j == i)
            self.assertEqual((phase, v[0], len(v) % 7), (3, "1", 4))
            last = 3*(i+len(v)-1)+1
            check = 3*(i+len(v[:-2]))+3
            self.assertLessEqual(check, last)
            elapsed = launch(3*i, v)-launch(0, w)
            self.assertGreaterEqual(elapsed, age+2*(1 << last)+3738)
        self.assertEqual(count, 26)
