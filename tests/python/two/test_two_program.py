import itertools
import unittest

from research.two.program import two_program as tp


class Phases(unittest.TestCase):
    def test_exit_bits(self):
        for bits in itertools.product((False, True), repeat=3):
            table = (tp.Line(0, *bits),)
            for k, (x, y) in enumerate(((0, 2), (0, 0), (2, 0))):
                t = (59, 251, 443)[k]
                visits = tp.replay(table, 0, x, y, t+578, word=11)
                self.assertEqual(visits[2][0], t)
                self.assertEqual(visits[2][1].pc, "stop" if bits[k] else
                                 ("growY" if k == 2 else "growX"))
                self.assertEqual(len(visits), 3 if bits[k] else 4)

    def test_transient_and_cycle(self):
        for q in range(3):
            for x in range(5):
                for y in range(5):
                    n = min(x, y)
                    phase = q
                    for _ in range(n):
                        phase = tp.EXAMPLE[phase].go
                    exit_index = 0 if x < y else 1 if x == y else 2
                    date = 576*n+59+192*exit_index
                    visits = tp.replay(tp.EXAMPLE, q, x, y, date+577, word=37*x)
                    self.assertEqual(visits[2*n], (576*n, tp.State("x", phase, x-n, y-n)))
                    self.assertEqual(visits[2*n+2][0], date)
                    stops = [t for t, s in visits if s.pc == "stop"]
                    self.assertEqual(stops, [date] if tp.EXAMPLE[phase][exit_index+1] else [])

    def test_no_lookahead(self):
        row = tp.install(tp.EXAMPLE, 0, 3, 5)
        visits = tp.observe(row, 2500)
        self.assertEqual(visits[-1], (1787, "stop"))
        for t in (0, 56, 57, 58, 575, 576, 1786, 1787):
            self.assertEqual(tp.observe(row, t), [v for v in visits if v[0] <= t])

    def test_scalar(self):
        table = (tp.Line(0, False, True, True),)
        self.assertEqual(tp.replay(table, 0, 1, 0, 445, 7, "python")[-1],
                         (443, tp.State("stop", None, 0, 0)))

    def test_reject_invalid(self):
        for table in ((), (tp.Line(1, True, True, True),)):
            with self.assertRaises(ValueError):
                tp.install(table, 0, 0, 0)
        for a in ((-1, 0, 0), (0, -1, 0), (0, 0, -1)):
            with self.assertRaises(ValueError):
                tp.install(tp.EXAMPLE, 0, *a)
        with self.assertRaises(ValueError):
            tp.train_x([], 0)
        with self.assertRaises(ValueError):
            tp.replay(tp.EXAMPLE, 0, 1, 1, -1)
