import unittest

from research.compass_growth.counter_race_grid.compass_growth_counter_race_grid import (
    BACK, BEGIN, CREDIT, D0, D1, D2, ENTER, GROW, REFILL, STOP, TABLE, Watch,
    grid, observe, parse, replay, route, tick,
)
from research.compass_growth.counter_race_march.compass_growth_counter_race_march import encode
from research.two_ray.overview.two_ray import State, validate


class TestGrid(unittest.TestCase):
    def test_parser(self):
        self.assertEqual(parse(""), grid(0, 0, 0))
        self.assertEqual(parse("11001"), grid(3, 2, 1))
        self.assertEqual(parse("110100"), grid(3, 2, 1))
        for n in range(7):
            for i in range(n+1):
                left = "1"*i+"0"*(n-i)
                for j in range(n+1):
                    right = "1"*j+"0"*(n-j)
                    self.assertEqual(parse(left+right), grid(n, i, j))

    def test_independent(self):
        depth = 10
        for n in range(3):
            for i in range(n+1):
                for j in range(n+1):
                    b = grid(n, i, j)
                    self.assertEqual((b.x, b.h), (grid(n, i, 0).x, grid(n, i, 0).h))
                    self.assertEqual(b.y, grid(n, 0, j).y)
                    row = encode(b.h, b.u, depth)
                    other = encode(b.h, b.y, depth)
                    self.assertEqual(row >> (depth+858*b.x), other >> depth)
                    self.assertEqual(row.bit_length(), depth+16+429*b.u)

    def test_ternary(self):
        for n in range(12):
            for i in range(n+1):
                for j in range(n+1):
                    b = grid(n, i, j)
                    m = b.x+b.y//3
                    self.assertEqual(b.y % 3, 0)
                    self.assertEqual(m, 3**max(2*n, n+2)+2*3**i+3**j)
                    for _ in range(min(i, j)+int(i == j)):
                        self.assertEqual(m % 3, 0)
                        m //= 3
                    self.assertGreater(m, 0)
                    self.assertEqual(m % 3, 1 if j <= i else 2)
                    self.assertLessEqual(b.u-m, b.h)
                    self.assertEqual(b.u <= b.h, j <= i)

    def test_grid(self):
        validate(TABLE, State(ENTER, 0, 0))
        for word, decision, alarm in (
            ("", 26892, 29198), ("00", 69792, 75530), ("01", 62356, None),
            ("10", 62928, 82394), ("11", 85236, 87542),
        ):
            b = parse(word)
            out = replay(b)
            self.assertEqual(out.first, alarm)
            self.assertEqual(out.events[-1].tick+1, decision)
            self.assertEqual(out.events[-1].next_pc, STOP if alarm else GROW)
            self.assertEqual(out.growth, 0 if alarm else out.through-decision+1)
            m, x = b.y, b.x
            starts, debits, credits, backs = [], [], [], []
            while True:
                t = 858*(b.u-2*x-m)
                starts.append((ENTER, 0, 858*x) if x else (BEGIN, t+25, 0))
                for i in range(1, m+1):
                    site = 858*x+286*i+11
                    debits.append((D0+i % 3, t+286*i+7, site, int(i == m)))
                    if i < m and i % 3 == 2:
                        credits.append((t+286*i+8, site+1, 1))
                if m % 3:
                    break
                q = x+m//3
                for i in range(q+1):
                    backs.append((t+286*m+24+858*i, 858*(q-i)-1, REFILL if i < q else BEGIN))
                x, m = 0, q
            self.assertEqual([(e.w.pc, e.tick, e.w.j) for e in out.events
                              if e.w.pc in (ENTER, BEGIN)], starts)
            self.assertEqual([(e.w.pc, e.tick, e.w.j+29, e.bit) for e in out.events
                              if D0 <= e.w.pc <= D2], debits)
            self.assertEqual([(e.tick, e.w.j+29, e.bit) for e in out.events
                              if e.w.pc == CREDIT], credits)
            self.assertEqual([(e.tick, e.w.j, e.next_pc) for e in out.events
                              if e.w.pc == BACK], backs)
            for a, z in zip(out.events, out.events[1:]):
                pc, lag, dist = route(a.w.pc, a.w.j == -1, a.bit)
                self.assertEqual((z.w.pc, z.tick-a.tick, z.w.j-a.w.j), (pc, lag, dist))

    def test_divergence(self):
        yes, no = replay(parse("00")), replay(parse("01"))
        a, b = next((a, b) for a, b in zip(yes.events, no.events) if a != b)
        self.assertEqual((a.tick, a.w), (b.tick, b.w))
        self.assertEqual((a.tick, a.w.j+29), (24031, 25751))
        self.assertEqual((a.bit, a.next_pc), (1, BACK))
        self.assertEqual((b.bit, b.next_pc), (0, D1))

    def test_speed(self):
        for pc in range(len(TABLE)):
            for j in (-1, 0, 6381):
                for bit in (0, 1):
                    nxt, lag, d = route(pc, j == -1, bit)
                    self.assertTrue(1 <= lag <= 857)
                    self.assertLessEqual(abs(d), lag)
                    w = Watch(pc, j)
                    for _ in range(lag):
                        v = tick(w, bit)
                        self.assertLessEqual(abs(v.j-w.j), 1)
                        self.assertLessEqual(abs(v.rest), v.wait)
                        w = v
                    self.assertEqual(w, Watch(nxt, j+d))

    def test_invalid(self):
        for args in ((-1, 0, 0), (0, 0, 1), (1, 2, 0)):
            with self.assertRaises(ValueError):
                grid(*args)
        with self.assertRaises(ValueError):
            parse("0a")
        with self.assertRaises(ValueError):
            observe(0, 1, 0, 0)


if __name__ == "__main__":
    unittest.main()
