from unittest import TestCase

from research.copper_guard.fork.copper_guard_fork import (
    check, encode, exhaustive, program, records, request, retained, span, stride,
)
from research.copper.twice.copper_twice import age
from research.general.rule30.rule30 import Program


class TestGuardFork(TestCase):
    def test_all_small_programs(self):
        self.assertEqual(exhaustive(), 1680)

    def test_alignment(self):
        p = Program(("11", "0", "001"))
        self.assertEqual(span(p), 36)
        for j, r in enumerate(p.rules):
            self.assertEqual(program(p).rules[12*j+6], encode(r))
            self.assertFalse(program(p).rules[12*j+5])
        for b in ("0", "1"):
            out = records(p, b)
            self.assertEqual(out.index("1"), 4+int(b))
            self.assertEqual(records(p, b, literal=True).index("1"), 6+int(b))
        w = "1101"
        a, b = check(p, w, 0), check(p, w, 1)
        self.assertEqual(a.generated[1:], b.generated[1:])
        self.assertEqual((a.generated[0], b.generated[0]), ("0", "1"))
        self.assertEqual((a.tick, a.origin, a.due), (b.tick, b.origin, b.due))
        empty = stride(p)*(age(a.stop, "")-age(0, request(p, w, 0)))
        self.assertLessEqual(empty, a.due)
        self.assertLessEqual(a.due, empty+128)

    def test_arbitrary_continuation(self):
        p = Program(("11",))
        live = check(p, "1", 1, 512)
        self.assertIsNone(live.stop)
        self.assertEqual(live.boundary, tuple(live.second+1+12*i for i in range(513)))
        missed = check(p, "0", 1)
        self.assertEqual(missed.stop, missed.second+13)
        self.assertEqual(len(missed.boundary), 2)

    def test_bounds(self):
        p = Program(("",))
        with self.assertRaises(ValueError):
            check(p, "", 2)
        with self.assertRaises(ValueError):
            check(p, "0", 1, -1)
        with self.assertRaises(ValueError):
            retained("0 1")
