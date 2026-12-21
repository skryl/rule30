import os
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_saturate as lookup

NATIVE = lookup.flag.EXE.is_file() and lookup.flag.PRELOAD.is_file()
LARGE = NATIVE and os.environ.get("RULE30_PRIME_SATURATE") == "1"
START = "0010011001010"
ONE = "0100000000000"
PAIR = [(START, [lookup.Inst("x", "1211", "0011")]), (ONE, [])]


class PrimeSaturate(TestCase):
    def setUp(self):
        self.program = lookup.cascade.tally.compile_terms(())

    def test_complete_table(self):
        for word in range(8192):
            table = f"{word:013b}"
            code = lookup.compile_table(table)
            self.assertEqual(len(code), 13)
            self.assertLessEqual(max(code), 12)
            self.assertLessEqual(sum(code), 13)
            for i in range(14):
                self.assertEqual(lookup.apply(table, i), int(table[min(i, 12)]))

    def test_sizes(self):
        points = list(lookup.schedule(self.program, 4, PAIR))
        p, q = points
        self.assertEqual((p.wall, q.wall), (116976, 1347038))
        self.assertEqual(q.age, 10*p.age+5910+3340)
        self.assertEqual(q.wall, p.wall+109700+168*p.age+61962)
        for field in ("0", "2"*13, "1"*14):
            with self.assertRaises(ValueError):
                lookup.compile_table(field)
        with self.assertRaises(ValueError):
            lookup.apply(ONE, -1)

    @skipUnless(lookup.flag.PRELOAD.is_file(), "build preload_fast")
    def test_layout(self):
        ops = PAIR[:1]
        a = lookup.install(self.program, {"x": 0}, "100", ops)
        b = lookup.install(self.program, {"x": 1}, "110", ops)
        self.assertEqual(a.points, b.points)
        p, = a.points
        self.assertEqual(len(a.row.data), p.wall+5850)
        self.assertEqual((len(a.row.left), a.row.right), (5850, "0"))
        self.assertEqual(a.row.left, b.row.left)
        self.assertEqual(int(a.row.data, 2) ^ int(b.row.data, 2),
                         (1 << -a.literal(1)) | (1 << -p.pin(0)))

    @skipUnless(NATIVE, "build orbit_fast and preload_fast")
    def test_tail(self):
        table = "1011001001101"
        for i in (0, 7, 12, 14):
            bits = "1"*i+"0"*(14-i)
            _, [s], _ = lookup.replay(self.program, {}, bits, [(table, [])])
            bit = int(table[min(i, 12)])
            self.assertEqual((s.count, s.decision), (i, bit))
            self.assertEqual(s.balances, (0, 0, 0) if bit else (0, 1, 2))

    @skipUnless(LARGE, "set RULE30_PRIME_SATURATE=1 for two successive score tables")
    def test_repeat(self):
        _, natural, forced = lookup.replay(self.program, {"x": 1}, "1100", PAIR, at=0)
        self.assertEqual(natural, [lookup.cascade.Stage(2, 1, 1, (0, 0)),
                                   lookup.cascade.Stage(0, 0, 0, (0, 1, 2))])
        self.assertEqual(forced, [lookup.cascade.Stage(2, 1, 0, (0, 1)),
                                  lookup.cascade.Stage(1, 1, 1, (0, 0, 0))])

    @skipUnless(LARGE, "set RULE30_PRIME_SATURATE=1 for a weighted input")
    def test_weighted(self):
        program = lookup.cascade.tally.compile_terms((("~x", 2),))
        _, [s], _ = lookup.replay(program, {"x": 0}, "", [(START, [])])
        self.assertEqual((s.count, s.decision), (2, 1))
