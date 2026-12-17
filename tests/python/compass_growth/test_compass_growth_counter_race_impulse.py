import unittest

from research.compass_growth.counter_race_grid.compass_growth_counter_race_grid import (
    BACK, BEGIN, CREDIT, D0, D1, D2, ENTER, GROW, STOP, TABLE, Watch, grid, parse, route,
)
from research.compass_growth.counter_race_impulse.compass_growth_counter_race_impulse import (
    Echo, advance, alarm, eastern, front, observe, padding, replay, tick, timer,
)


class TestImpulse(unittest.TestCase):
    def test_transit(self):
        for pc in range(len(TABLE)):
            for j in (-1, 0):
                for slow in (False, True):
                    for bit in (0, 1):
                        nxt, lag, displacement = route(pc, j == -1, bit)
                        if slow and D0 <= nxt <= D2:
                            lag += 286
                        self.assertTrue(1 <= lag <= 857)
                        w, flag = Watch(pc, j), slow
                        for _ in range(lag):
                            v, flag = tick(w, flag, bit)
                            self.assertLessEqual(abs(v.j-w.j), 1)
                            self.assertLessEqual(abs(v.rest), v.wait)
                            w = v
                        self.assertEqual((w, flag),
                                         (Watch(nxt, j+displacement), slow and nxt != BACK))

    def test_alarm(self):
        for n in range(7):
            base = 858*padding(n)
            for j in range(n+1):
                y = grid(n, 0, j).y
                t, pin = 572*y+7, base+286*y+11
                for i in range(n+1):
                    expect = 858*(2*padding(n)+4*(y//3))+26 if j <= i else None
                    self.assertEqual(alarm(t, pin, 7, timer(n, i)), expect)
        with self.assertRaises(AssertionError):
            alarm(t, pin, 5, timer(n, n))

    def test_skip(self):
        t, c, words = 7, 583, frozenset({7})
        skipped = front(t, c, words, 1019)
        while t < 1019:
            words = advance(words, t, c)
            c -= t % 2
            t += 1
        self.assertEqual(skipped, (c, words))

    def test_replay(self):
        for word, decision, first in (
            ("", 35472, 1168622), ("00", 93816, 3495518),
            ("01", 88096, None), ("10", 86952, 3495518), ("11", 110976, 3502382),
        ):
            b = parse(word)
            out = replay(b)
            self.assertEqual(out.first, first)
            self.assertEqual(out.events[-1].tick+1, decision)
            self.assertEqual(out.events[-1].next_pc, STOP if first else GROW)
            self.assertEqual(out.growth, 0 if first else out.through-decision+1)
            base = 858*padding(b.n)
            dock = base-858*b.x
            ends, debits, credits = [], [], []
            x, m = b.x, b.y
            while True:
                origin = 0 if x else 286*b.y+858*(b.u-m)
                stride = 572 if x else 286
                for k in range(1, m+1):
                    t, site = origin+stride*k+7, 858*x+286*k+11
                    debits.append((t, site, D0+k % 3, int(k == m)))
                    if k < m and k % 3 == 2:
                        credits.append((t+1, site+1, 1))
                ends.append(Echo(t, site+dock, D0+m % 3, 1, 0))
                if m % 3:
                    break
                x, m = 0, x+m//3
            self.assertEqual(out.echoes, tuple(ends))
            self.assertEqual([(e.tick, e.w.j+29, e.w.pc, e.bit) for e in out.events
                              if D0 <= e.w.pc <= D2], debits)
            self.assertEqual([(e.tick, e.w.j+29, e.bit) for e in out.events
                              if e.w.pc == CREDIT], credits)
            self.assertEqual([e.w.pc for e in out.events if e.w.pc in (ENTER, BEGIN)],
                             [ENTER]+[BEGIN]*(len(ends)-1))

    def test_independent(self):
        # Same raw launch, different later tests and alarm.
        a, b = replay(parse("01")), replay(parse("11"))
        self.assertEqual(a.echoes[0], b.echoes[0])
        self.assertNotEqual(a.echoes[1], b.echoes[1])
        self.assertIsNone(a.first)
        self.assertIsNotNone(b.first)
        # Same left position and timer. The first differing terminal sample
        # steers the reader in opposite directions.
        c = replay(parse("00"))
        yes, no = next((u, v) for u, v in zip(c.events, a.events) if u != v)
        self.assertEqual((yes.tick, yes.w), (no.tick, no.w))
        self.assertEqual((yes.tick, yes.bit, yes.next_pc), (48055, 1, BACK))
        self.assertEqual((no.bit, no.next_pc), (0, D1))

    def test_tampered_input(self):
        f = eastern(0, 0)
        start = 858*grid(0, 0, 0).x
        with self.assertRaisesRegex(AssertionError, "failed to restore"):
            observe(f._replace(row=f.row ^ 1), 858*padding(0)-start, start, f.day)


if __name__ == "__main__":
    unittest.main()
