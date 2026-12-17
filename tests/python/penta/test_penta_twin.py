import unittest

from research.penta.twin import penta_twin as twin
from research.penta.counter.penta_counter import TRANSFER


def literal_cycle(p, w):
    """Reference split-and-rotate on uncompressed symbolic words."""
    start = False
    last = ()
    if twin.controller(p, False, w[-1]).last:
        e = w[-1]
        w = w[:-1]
        start, = (q for q in (False, True) if twin.controller(p, q, e).ok)
        last = twin.controller(p, start, e).output
    x, y = [], []
    q = start
    for a in w:
        step = twin.controller(p, q, a)
        if step.last or not step.ok or (step.wrap and y):
            raise AssertionError("Invalid trajectory")
        (x if step.wrap else y).extend(step.output)
        q = step.move
    if q != start or len(x) != len(y) + len(last):
        raise AssertionError("Unbalanced trajectory")
    return tuple(y) + last + tuple(x)


class TwinTests(unittest.TestCase):
    PROGRAM = (("decX", 1, 2), ("incY", 0), ("decY", 3, 4), ("incX", 2), ("halt",))

    def test_table(self):
        symbols = twin.alphabet(len(self.PROGRAM))
        keys = set(symbols)
        self.assertEqual(len(symbols), 57 * (len(self.PROGRAM) + 1))
        self.assertEqual(len(keys), len(symbols))
        self.assertEqual(symbols[55], twin.ALARM)
        for a in symbols:
            lo, hi = (twin.controller(self.PROGRAM, q, a) for q in (False, True))
            self.assertEqual(lo.wrap, hi.wrap)
            self.assertEqual(lo.last, hi.last)
            self.assertTrue(lo.ok or hi.ok)
            for e in (lo, hi):
                self.assertEqual(len(e.output), 2)
                self.assertTrue(keys.issuperset(e.output))
            if lo.ok and hi.ok:
                self.assertFalse(lo.move)
                self.assertTrue(hi.move)
                self.assertFalse(lo.last)

    def test_literal(self):
        for pc in range(len(self.PROGRAM)):
            for x, y in [(0, 0), (0, 3), (4, 0), (3, 2)]:
                h = 2**x + 2**y + 3
                w = twin.encode(self.PROGRAM, pc, x, y, h)
                self.assertEqual(len(w), 2 * h)
                self.assertNotIn(twin.ALARM, w)
                for _ in range(6):
                    v = literal_cycle(self.PROGRAM, w)
                    self.assertEqual(v, twin.cycle(self.PROGRAM, w))
                    self.assertNotIn(twin.ALARM, v[:-1])
                    self.assertEqual(len(v), 2 * len(w))
                    w = v

    def test_both_registers(self):
        for x in range(6):
            for y in range(4):
                n = 2 * (2 * x + y) + 2
                rows = list(twin.replay(self.PROGRAM, 0, x, y, 45, n + 4))
                self.assertEqual([r.alarm for r in rows], [False] * n + [True] * 4)
                self.assertEqual(rows[-1].state, (4, x + y, 0))
                self.assertEqual([r.length for r in rows], [180 * 4**j for j in range(n + 4)])

    def test_shared_calendar(self):
        a = list(twin.replay(TRANSFER, 0, 0, 3, 12, 100))
        b = list(twin.replay(TRANSFER, 0, 3, 0, 12, 100))
        self.assertEqual([r.length for r in a], [r.length for r in b])
        self.assertEqual(next(r.n for r in a if r.alarm), 1)
        self.assertEqual(next(r.n for r in b if r.alarm), 7)
        self.assertTrue(all(r.alarm for r in b[7:]))
        self.assertEqual(b[-1].length, 48 * 4**99)
        self.assertLess(b[-1].runs, 40)

    def test_live_loop(self):
        program = (("incX", 1), ("decX", 0, 2), ("halt",))
        rows = list(twin.replay(program, 0, 2, 3, 15, 250))
        self.assertFalse(any(r.alarm for r in rows))
        self.assertEqual(rows[-1].state, (1, 3, 3))

    def test_calendar_recurrence(self):
        frame, price, h = 19, 141, 22
        elapsed = 10 * frame * h
        for n in range(100):
            width = h * 4**n
            elapsed += price * width
            self.assertEqual(twin.date(frame, price, h, n), elapsed - 7)
            elapsed += price * (2 * width)

    def test_fixed_dates(self):
        for frame, price in ((0, 7), (1, 20), (22, 440), (100, 1000001)):
            for j in range(12):
                self.assertEqual(twin.tick(frame, price, j + 1),
                                 4 * twin.tick(frame, price, j) + 3 * (price - 10 * frame + 7))
            for m in (0, 1, 2, 8, 211):
                pad = twin.warmup(frame, price, m)
                self.assertEqual(pad % 5, 0)
                if m:
                    self.assertLess(twin.tick(frame, price, 2 * m - 1), pad)
                for n in range(12):
                    self.assertEqual(twin.tick(frame, price, 2 * m + n),
                                     pad + twin.date(frame, price, 16**m, n))

    def test_bad_word(self):
        with self.assertRaises(ValueError):
            twin.encode(TRANSFER, 0, 0, 0, 4)
        with self.assertRaises(ValueError):
            twin.cycle(TRANSFER, (twin.ALARM, twin.ALARM))


if __name__ == "__main__":
    unittest.main()
