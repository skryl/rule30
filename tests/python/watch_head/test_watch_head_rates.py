import itertools
import unittest
from dataclasses import replace

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.watch_head.rates.watch_head_rates import STRIDE, TICK, State, compare, data, decode, port, replay, seed


class Rates(unittest.TestCase):
    def test_all_bits(self):
        for bits in itertools.product(range(2), repeat=5):
            s = State(*bits)
            self.assertEqual(s.bits, bits)
            _, rows = replay(s, 4)
            for old, new in zip(rows, rows[1:]):
                self.assertEqual(new.u-old.u, 1-old.hand)
                self.assertEqual(new.v-old.v, old.hand)
                x = old.u % 2 == old.v % 2 if old.hand else old.u % 2
                self.assertEqual((new.a-old.a, new.b-old.b), (x, 1-x))
            self.assertEqual(tuple(b-a for a, b in zip(s.amounts, rows[-1].amounts)), s.rates)

    def test_independent_markers(self):
        start = State(1, 2, 3, 4)
        base = seed(start, "010")
        for i, field in enumerate(("a", "b", "u", "v")):
            other = replace(start, **{field: start.amounts[i]+2})
            self.assertEqual(start.bits, other.bits)
            rows = (base, seed(other, "010"))
            for t in (0, TICK*3):
                width = max(len(row.data) for row in rows)
                w = [(t, -27-t-10, width+2*t+20)]
                first, second = (Row(sample(row, w)[1][0], w[0][1]) for row in rows)
                self.assertEqual(first.data[:t-first.start], second.data[:t-second.start])
                self.assertEqual(data(first, 3), data(second, 3))
                a, b = decode(first), decode(second)
                self.assertEqual(b, replace(a, **{field: a.amounts[i]+2}))

    def test_one_cell_changes_rates(self):
        s = State(3, 5, 9, 10)
        t = replace(s, hand=1)
        a, b = seed(s), seed(t)
        self.assertEqual([i+a.start for i, (x, y) in enumerate(zip(a.data, b.data)) if x != y],
                         [-22])
        self.assertEqual(s.rates, (3, 1, 2, 2))
        self.assertEqual(t.rates, (1, 3, 2, 2))
        self.assertEqual(replay(s, 8)[1][-1].amounts, (9, 7, 13, 14))
        self.assertEqual(replay(t, 8)[1][-1].amounts, (5, 11, 13, 14))

    def test_fresh_writes(self):
        for u, v, s, k in itertools.product(range(2), range(2), range(2), (1, 2)):
            _, point, out, x, y = compare(State(2, 1, u, v, s), k, "101")
            q = (s+k) % 2 == 1
            self.assertEqual(point, (TICK*k, TICK*k-(24 if q else 23)))
            self.assertEqual(out, TICK*(k+(1 if q else 2)))
            self.assertEqual(int(x, 2) ^ int(y, 2), 3)

    def test_close_pair(self):
        for delta in (0, 1):
            _, visits = replay(State(0, 2, 4, 4+delta), 8)
            for i in range(0, 8, 2):
                a, b, c = visits[i:i+3]
                self.assertEqual(a.u == a.v, b.u != b.v)
                self.assertEqual(b.u == b.v, c.a == b.a+1)
                self.assertEqual(b.u != b.v, c.b == b.b+1)

    def test_parity_limit(self):
        a = State(0, 0, 1, 2)
        b = State(0, 0, 1, 4)
        x = replay(a, 2)[1]
        y = replay(b, 2)[1]
        self.assertEqual(x[1].u, x[1].v)
        self.assertNotEqual(y[1].u, y[1].v)
        self.assertEqual([r.bits for r in x], [r.bits for r in y])

    def test_arbitrary_extra_records(self):
        s = State(1, 2, 3, 4)
        self.assertEqual(replay(s, 5, "010111")[1], replay(s, 5, "011001")[1])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the long replay")
    def test_long_run(self):
        s = State(7, 0, 2, 9)
        _, v = replay(s, 64, "11100010101")
        self.assertEqual(v[-1].amounts, (55, 16, 34, 41))

    def test_python(self):
        s = State(0, 0, 1, 1)
        self.assertEqual(replay(s, 2)[1], replay(s, 2, backend="python")[1])

    def test_validation(self):
        with self.assertRaises(ValueError):
            State(-1, 0, 0, 0)
        with self.assertRaises(ValueError):
            State(0, 0, 0, 0, 2)
        s = State(0, 0, 0, 0)
        with self.assertRaises(ValueError):
            replay(s, 0)
        with self.assertRaises(ValueError):
            compare(s, 0)
        with self.assertRaises(ValueError):
            seed(s, "q")
        with self.assertRaises(ValueError):
            decode(Row("1"+port(s.bits)+"0"*STRIDE, -27))
        with self.assertRaises(ValueError):
            decode(Row("001"))
        with self.assertRaises(ValueError):
            data(seed(s), 2)
