import unittest

from research.two_feedback.boundary.two_feedback_boundary import (
    FINALS, MAPS, Rule, check_flags, compile_board, replay,
)


class BoundaryTest(unittest.TestCase):
    def test_preimages(self):
        check_flags()
        self.assertEqual(len(FINALS), 16)
        for mask, w in FINALS.items():
            self.assertEqual(len(w), 6)
            for level in range(4):
                j = level
                for q in w:
                    j = MAPS[q][j]
                self.assertEqual(j, 0 if (mask >> level) & 1 else 2)

    def test_unbounded(self):
        rules = (Rule(1, MAPS[0], 5), Rule(0, MAPS[1], 4))
        for x, y in ((0, 0), (0, 6), (1, 3), (2, 4), (2, 6)):
            row, times = compile_board(rules, x, y)
            tick = 13*((len(row.data)-102)//72)+4
            for edit in [None, *range(x+1)]:
                trace = replay(row, times, edit)
                l, h = min(y, 3), max(0, y-3)
                self.assertEqual(len(trace.samples), x+1)
                for i, s in enumerate(trace.samples):
                    self.assertEqual(s.tick, 546*times[i])
                    self.assertEqual(s.x_zero, i == x)
                    self.assertEqual(s.y_small, h == 0)
                    self.assertEqual(s.level, l)
                    self.assertEqual(s.y_zero, h+l == 0)
                    if i == edit:
                        l ^= 2
                    if i < x:
                        if h:
                            h -= 1
                        else:
                            l = rules[i % 2].transfer[l]
                accept = (rules[x % 2].accept >> l) & 1
                self.assertEqual(trace.hits, (tick,) if accept else ())

    def test_shared_prefix(self):
        rules = (Rule(0, MAPS[2], 7),)
        rows = [compile_board(rules, 1, y)[0] for y in range(4)]
        self.assertEqual(len({r.data[:-102] for r in rows}), 1)
