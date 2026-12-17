"""Literal cyclic tag and Rule 30 checks for the two-operand installation."""
from collections import deque
import unittest

from research.compass_bell.crest_split import compass_bell_crest_split as s
from research.general.orbits.orbits import sample


class SplitTest(unittest.TestCase):
    def test_source(self):
        for h in range(5):
            for n in range(2**h+1):
                for m in range(2**h):
                    w = s.seed(h, m, n)
                    self.assertEqual(s.decode(w), (h, m, n))
                    k = s.date(h, m, n)
                    self.assertEqual(k % 36, s.MARK)
                    self.assertLess(7*k+2, s.deadline(h, 0))
                    queue = deque(w)
                    marks = []
                    for j in range(k+1):
                        if queue.popleft() == "1":
                            if j % 36 == s.MARK:
                                marks.append(j)
                            queue.extend(s.TABLE.rules[j % 36])
                    self.assertEqual(marks, [k] if m < n else [])

    def test_replay(self):
        for h in range(2):
            for n in range(2**h+1):
                for m in range(2**h):
                    r = s.replay(h, m, n)
                    self.assertEqual(r.alarm, s.deadline(h, m) if m < n else None)
                    self.assertGreater(r.queue, 0)

    def test_single_site(self):
        for m, n in ((0, 1), (1, 1)):
            row = s.encode(s.seed(1, m, n))
            t = s.deadline(1, m)
            _, (gate, detector) = sample(row, [(t-1, -1, 4), (t, 0, 2)], flip=(t-1, -1))
            self.assertEqual(gate, str(int(m < n))+"100")
            self.assertEqual(detector == "01", m == n)
