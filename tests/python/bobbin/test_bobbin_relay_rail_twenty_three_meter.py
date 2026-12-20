from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_meter import (
    CONTROL, DRIFT, LEFT, RIGHT, TICKS, WIDTH, command, field, first,
    install, pair, read, switch,
)
from research.general.orbits.orbits import sample


class TestMeter(TestCase):
    def test_disjoint(self):
        for a, b, op in product((0, 1), (0, 1), CONTROL):
            w = command(a, b, op)
            self.assertEqual((len(w), w[:240], w[240:508], w[508:]),
                             (WIDTH, field(LEFT[a]), field(RIGHT[b]), field(CONTROL[op])))

    def test_single(self):
        for a, b, c, op in product((0, 1), (0, 1), (0, 1), CONTROL):
            row = install(str(a), str(b), op, c)
            _, r = read(row, 1)
            q, z = divmod(a+b+c, 2)
            self.assertEqual((r.carries[0], r.sums), (str(c), str(z)))
            if op == "-" and z:
                self.assertEqual((r.alarms, r.registers), ("1", (0,)))
            else:
                self.assertEqual((r.alarms, r.registers, r.carries[1]),
                                 ("0", (0, z if op == "+" else 0), str(q)))

    def test_live_add_and_count(self):
        rng = Random(800)
        for length in (6, 18, 28):
            a, b = ["".join(rng.choices("01", k=length)) for _ in range(2)]
            ops = "+"*(length//2)+"".join(rng.choices("+.-", k=length-length//2))
            c = rng.randrange(2)
            row = install(a, b, ops, c)
            _, r = read(row, length)
            i = 0
            for j, (x, y, op) in enumerate(zip(a, b, ops, strict=True)):
                self.assertEqual((r.carries[j], r.registers[j]), (str(c), i))
                c, z = divmod(int(x)+int(y)+c, 2)
                self.assertEqual(r.sums[j], str(z))
                i += {"+": z, "-": -z, ".": 0}[op]
                self.assertEqual(r.alarms[j], str(int(i < 0)))
                if i < 0:
                    break
            else:
                self.assertEqual((r.carries[-1], r.registers[-1]), (str(c), i))
            if length == 6:
                self.assertEqual(read(row, length, backend="python")[1], r)

    def test_pair_stream(self):
        for m, n in ((0, 0), (1, 2), (7, 1), (12, 12), (6, 10)):
            row = pair(m, n)
            self.assertEqual((len(row.left), row.right), (1600, "0"))
            run = 2*(m+n)+3
            self.assertEqual(first(row, run)[1], 4*m+1 if n > m else None)
            _, r = read(row, run)
            self.assertEqual(max(r.registers), m)
            self.assertEqual(r.registers[-1], max(m-n, 0))

    def test_one_bit(self):
        for m in (0, 2, 15):
            cold, hot = switch(m, 0), switch(m, 1)
            self.assertEqual(cold.left, hot.left)
            self.assertEqual(int(cold.data, 2) ^ int(hot.data, 2), 1 << 9)
            stop = 4*m+4
            self.assertEqual(first(cold, stop+5)[1], stop-1)
            self.assertIsNone(first(hot, stop+5)[1])
            _, r = read(cold, stop)
            _, s = read(hot, stop)
            self.assertEqual(r.carries, "0"*stop)
            self.assertEqual(s.carries, "1"+"0"*stop)
            self.assertEqual(r.sums[1:], s.sums[1:])
            self.assertEqual(s.registers[1:-1], tuple(i+1 for i in r.registers[1:]))

    def test_literal(self):
        row = install("110", "010", "++.", 1, period=("10", "11", "+."))
        windows = [(TICKS*j, -DRIFT*j-15-WIDTH, WIDTH) for j in range(9)]
        _, data = sample(row, windows)
        src = zip("110"+"10"*3, "010"+"11"*3, "++."+"+."*3, strict=True)
        self.assertEqual([w[::-1] for w in data], [command(int(x), int(y), z) for x, y, z in src])

    def test_invalid(self):
        for a, b, ops in (("1", "11", "-"), ("0", "2", "."), ("0", "0", "*")):
            with self.assertRaises(ValueError):
                install(a, b, ops)
        with self.assertRaises(ValueError):
            install("0", "0", ".", period=("", "", ""))
        with self.assertRaises(ValueError):
            pair(-1, 0)
        with self.assertRaises(ValueError):
            switch(0, 2)
