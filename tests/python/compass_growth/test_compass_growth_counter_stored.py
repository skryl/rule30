import itertools
import unittest

from research.compass_growth.counter_stored.compass_growth_counter_stored import (
    Deferred, Probe, State, encode, install, observe, parse, plan, run, size, tag, tick, unpack,
)
from research.compass_growth.counter_table.compass_growth_counter_table import level
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class StoredGrowthTests(unittest.TestCase):
    def test_all_two_label_tables(self):
        lines = [("halt",)]
        for axis in "XY":
            lines.extend(("inc"+axis, i) for i in range(2))
            lines.extend(("dec"+axis, i, j) for i, j in itertools.product(range(2), repeat=2))
        self.assertEqual(len(lines), 13)
        codes = set()
        for table in itertools.product(lines, repeat=2):
            for pc in range(2):
                n = tag(table, pc)
                self.assertEqual(unpack(n), (table, pc))
                self.assertLess(n, 1 << size(1))
                codes.add(n)
        self.assertEqual(len(codes), 338)
        self.assertEqual(level((1 << size(1))-1, 0), 13)

    def test_binary_input(self):
        table = (("decX", 0, 1), ("halt",))
        c = State(0, 1, 1)
        self.assertEqual(encode(table, c), "1011101111111011101011111101101")
        self.assertEqual(parse(encode(table, c)), (table, c))
        big = tuple(("decY", q, (q+1) % 41) for q in range(41))
        for pc in (0, 20, 40):
            d = State(pc, 10003, 200005)
            self.assertEqual(parse(encode(big, d)), (big, d))

    def test_ordinary_visits_and_flips(self):
        for axis in "XY":
            table = (("dec"+axis, 0, 1), ("halt",))
            c = State(0, 1, 1)
            word = encode(table, c)
            path = list(run(word, 3))
            if axis == "X":
                self.assertEqual([v.tick for v in path], [
                    1, 20412310228119060484, 4780952992453649170438,
                ])
            self.assertEqual([v.read.gate.bit for v in path], [0, 1, 1])
            for i, v in enumerate(path):
                r = v.read.gate
                self.assertEqual(v.read.table, table)
                self.assertEqual((r.state, r.target), (c, c.step(table)))
                self.assertEqual(r.alarm, i == 2)
                if i:
                    self.assertEqual(v.tick, path[i-1].tick+1+path[i-1].remaining)
                delay, alt = tick(0, v.probe.flip(r.port))
                self.assertIsInstance(delay, Deferred)
                self.assertEqual(alt.table, table)
                self.assertEqual((alt.gate.state, alt.gate.bit), (c, 1-r.bit))
                self.assertFalse(alt.gate.alarm)
                if i < 2:
                    self.assertNotEqual(r.target.pc, alt.gate.target.pc)
                c = r.target

    def test_increment_and_degenerate_exit(self):
        for axis in "XY":
            table = (("inc"+axis, 0),)
            for i, v in enumerate(run(encode(table, State(0, 0, 0)), 4)):
                g = v.read.gate
                delay, alt = tick(0, v.probe.flip(g.port))
                self.assertIsInstance(delay, Deferred)
                self.assertEqual(g.target.x+g.target.y, i+1)
                self.assertEqual(alt.gate.target, g.state)
            table = (("dec"+axis, 0, 0),)
            v, = run(encode(table, State(0, 0, 0)), 1)
            delay, alt = tick(0, v.probe.flip(v.read.gate.port))
            self.assertIsInstance(delay, Deferred)
            self.assertEqual(v.read.gate.target, alt.gate.target)

    def test_table_in_row(self):
        # Both programs agree at the initial instruction.
        c = State(0, 0, 1)
        drain = (("decX", 0, 1), ("halt",))
        grow = (("decX", 0, 1), ("incY", 1))
        a, b = encode(drain, c), encode(grow, c)
        self.assertNotEqual(a, b)
        self.assertNotEqual(install(a).date, install(b).date)
        for word, table in ((a, drain), (b, grow)):
            first, second = run(word, 2)
            self.assertEqual(observe(first.probe).table, table)
            self.assertEqual(observe(second.probe).table, table)
            self.assertEqual(second.read.gate.alarm, table == drain)

    def test_clock_and_physical_alignment(self):
        # No row is inspected during a pure decrement.
        for n in (1, 100, 10**50):
            self.assertEqual(tick(n, None), (n-1, None))
        table = (("halt",),)
        c = State(0, 0, 0)
        visit, = run(encode(table, c), 1)
        t = visit.probe.width//2
        nxt = plan(table, c, 2*t)
        a = nxt.address.prior//2
        j = nxt.address.ray
        u = a+(t-a) % nxt.address.radix
        _, (suffix,) = sample(Row("1"), [(u, u+j, 1-j)], "python")
        self.assertEqual(suffix, visit.probe.suffix(nxt.address))
        for pad, fill in ((0, "0"), (8, "1")):
            word = "1"+fill*(2*t-len(suffix))+suffix
            row = Row("0"*pad+word+"000", 51-2*t-pad)
            p = Probe.capture(row)
            self.assertEqual(tick(0, p), (visit.remaining, visit.read))
            delay, alt = tick(0, p.flip(visit.read.gate.port))
            self.assertEqual(delay, Deferred(2294220))
            self.assertFalse(alt.gate.alarm)

    def test_invalid(self):
        for word in ("", "1", "00", "000", "000z"):
            with self.assertRaises(ValueError):
                parse(word)
        with self.assertRaises(ValueError):
            Probe.capture(Row("0"))
        with self.assertRaises(ValueError):
            tick(-1, None)
        with self.assertRaises(ValueError):
            encode((("incX", 1),), State(0, 0, 0))
        with self.assertRaises(ValueError):
            tag((), 0)
