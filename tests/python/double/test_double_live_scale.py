from unittest import TestCase

from research.double.live_scale import double_live_scale as sc


def levels(visits):
    return [(t, s.x+s.y, s.pc.fast) for t, s in visits
            if s.pc.label == "test" and s.pc.fresh and not s.pc.half]


class ScaleTest(TestCase):
    def test_three_controllers_one_grid(self):
        # After two real pairs the 3-state control switches to slow.
        switched = (sc.Line(1, True), sc.Line(2, True), sc.Line(0, False))
        cases = (
            (sc.FAST, [(0, 4, True), (13952, 6, True), (27904, 9, True)], 12),
            (sc.SLOW, [(0, 4, False), (13952, 2, False), (27904, 1, False)], 0),
            (switched, [(0, 4, True), (13952, 6, False), (27904, 3, False)], 1),
        )
        for table, expected, final in cases:
            visits = sc.replay(1, 4, 4, table=table, word=0xAFF)
            self.assertEqual(levels(visits), expected)
            self.assertEqual(visits[-1], (41787, sc.State(sc.PC("stop"), 0, final)))
        self.assertEqual([t for t, s in sc.replay(1, 4, 4) if s.pc.label == "inc"][:3],
                         [3457, 3458, 3459])

    def test_data_identical_and_exact_prefix(self):
        for n in range(3):
            p, m = 1, 2
            width = 2*(sc.stretch(p, m)*m+1)
            b = sc.operand(p, m, n)
            self.assertEqual(b, b[:width]*sc.levels(width//2-1))
            full = sc.install(p, m, n, 17)
            ticks = 128*width+127
            short = sc._prefix(p, m, n, 17, ticks)
            self.assertEqual([full[i] for i in range(-123-ticks, 3+ticks)],
                             [short[i] for i in range(-123-ticks, 3+ticks)])
            visits = sc.observe(p, m, sc.FAST, 0, full, ticks, "python")
            self.assertEqual(visits, sc.observe(p, m, sc.FAST, 0, short, ticks, "python"))
            self.assertEqual(visits[-1][1].label, "stop" if n == 1 else "reject")

    def test_arbitrary_odd_credit(self):
        visits = sc.replay(2, 2, 2, backend="python")
        self.assertEqual(levels(visits), [(0, 2, True), (6528, 5, True)])
        self.assertEqual(visits[-1][1].pc.label, "reject")
        self.assertEqual([s.pc.paid for _, s in visits if s.pc.label == "inc"][:5],
                         list(range(5)))

    def test_exact_valuation(self):
        for n in range(9):
            v = sc.replay(0, 8, n)
            self.assertEqual(v[-1][1].pc.label,
                             "stop" if n in (1, 3, 4, 5, 7) else "reject")
        self.assertEqual(sc.replay(1, 0, 0)[-1][0], 1)
        with self.assertRaises(ValueError):
            sc.replay(1, 2, 3)
        with self.assertRaises(ValueError):
            sc.replay(-1, 1, 0)
