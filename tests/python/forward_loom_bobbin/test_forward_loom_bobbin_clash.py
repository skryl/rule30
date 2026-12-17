import itertools
import unittest

from research.forward_loom_bobbin.clash.forward_loom_bobbin_clash import (
    Comparison, ESCAPE, cells, parse, replay, row, seed, tags, tape, timer, total,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, State, count, send


class ClashTests(unittest.TestCase):
    def test_local_decode(self):
        for k, depth in itertools.product((1, 4, 5), range(4)):
            w = timer(k, depth)
            wrapped = timer(k, depth+1)
            self.assertEqual(len(w), k*6**depth)
            self.assertEqual(send(0, tuple(map(int, wrapped))), State(0, tuple(map(int, w))))
            self.assertEqual(send(4, tuple(map(int, wrapped))),
                             State(4, tuple(map(int, w.translate(ESCAPE)))))
            self.assertEqual(count(tags(w)), State(0, tuple(map(int, w))))
        with self.assertRaises(ValueError):
            timer(1, -1)

    def test_multiple_operands(self):
        for i, j, k in itertools.product(range(4), repeat=3):
            ps = [Comparison((i, k), j)]
            self.assertEqual(total(ps) == 0, max(i, k) <= j)
            s = State(0, tuple(map(int, seed(ps))))
            for n in range(7):
                self.assertEqual(row(ps, n), s)
                if n > j:
                    self.assertEqual(len(s.ones), total(ps))
                s = send(*s)

    def test_ordered_residuals(self):
        ps = list(map(parse, ('2,1/0', '3/2')))
        self.assertEqual(cells(*ps[0], 3), '221222'*5+'22222')
        self.assertEqual(cells(*ps[1], 3), '22222')
        self.assertEqual(total(ps), 40)
        last = list(replay(ps, False))
        self.assertEqual(last[-1][1], 10985)
        self.assertEqual(last[-1][2], last[-3][2])

    def test_replay(self):
        cases = [[], [parse('/1')], [parse('0/0')], [parse('1/0')]]
        for i, j, k, l in itertools.product(range(3), repeat=4):
            cases.append([Comparison((i,), j), Comparison((k,), l)])
        for ps, xy in itertools.product(cases, (False, True)):
            with self.subTest(ps=ps, xy=xy):
                _, _, w, _ = list(replay(ps, xy))[-1]
                self.assertEqual(not w, all(i <= j for xs, j in ps for i in xs))

    def test_commands(self):
        for xy, i in itertools.product((False, True), range(2)):
            ps = [Comparison((0, i), 0), parse('1/1')]
            rows = {t: w for _, t, w, _ in replay(ps, xy)}
            for t, (_, w) in enumerate(SOURCE.states(tape(ps, xy), max(rows))):
                if t in rows:
                    self.assertEqual(rows.pop(t), w)
            self.assertFalse(rows)

    def test_dates(self):
        good = list(map(parse, ('0,1/1', '2,1/2')))
        bad = list(map(parse, ('0,2/1', '2,1/2')))
        self.assertEqual(list(replay(good))[-1][1], 32775)
        self.assertEqual(list(replay(bad))[-3][1], 43595)
        self.assertEqual(total(bad), 5)
