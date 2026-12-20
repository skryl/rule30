from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_program import (
    Event, TESTS, WEST, install, read, repeat,
)


class TestProgram(TestCase):
    def compare(self, ops, carry=0, echoes=3, *, slow=False):
        row = install(ops, carry)
        self.assertEqual((len(row.data) % 20, row.left, row.right), (16, WEST, "0"))
        _, trace = read(row, ops, echoes)
        if slow:
            self.assertEqual(read(row, ops, echoes, backend="python")[1], trace)
        t, n, i, c = 0, 16, 0, carry
        for op, event in zip(ops, trace[:len(ops)], strict=True):
            if op in TESTS:
                self.assertEqual(event, Event(op, t, n, i, c, int(i > 0)))
                t, n, i, c = t+48, n+72, 0, int((i == 0) == (op == "Z"))
            else:
                q, z = divmod(c+int(op[0])+int(op[1]), 2)
                self.assertEqual(event, Event(op, t, n, i, c, z))
                i += {"+": z, "-": -z, ".": 0}[op[2]]
                self.assertGreaterEqual(i, 0)
                c, t, n = q, t+540, n+800
        e = (n-16)//4 % 5
        self.assertEqual(trace[len(ops):], [
            Event("echo", t+36*e+12*k, n+56*e+20*k, i, c, None) for k in range(echoes)
        ])

    def test_exterior(self):
        for c in (0, 1):
            self.compare((), c, 20)
        for length in range(7):
            ops = ["P", "10+", "Z"] * length
            a, b = install(ops, 0), install(ops, 1)
            self.assertEqual((a.left, a.right, a.start), (b.left, b.right, b.start))
            self.assertEqual(int(a.data, 2) ^ int(b.data, 2), 1 << 9)
            self.assertEqual(len(a.data) % 20, 16)

    def test_choices(self):
        for lead, op, c in product(("00+", "11+", "10+", "01."), TESTS, (0, 1)):
            self.compare([lead, op, "00+", op, "01+"], c, 7, slow=(lead == "00+"))

    def test_counter(self):
        for i in (1, 6, 20):
            self.compare(["10+"]*i + ["10-"]*(i-1) + ["P", "00+", "Z"], 0, 10)
            self.compare(["10+"]*i + ["11."], 0, 20)

    def test_random(self):
        rng = Random(588)
        for _ in range(7):
            ops = rng.choices(["Z", "P", "00+", "01+", "10+", "11+", "11.", "01."], k=18)
            for c in (0, 1):
                self.compare(ops, c)

    def test_repeat(self):
        for c in (0, 1):
            expected = "".join(str((j+c) % 2) for j in range(12))
            self.assertEqual(repeat(12, c)[1], expected)
            for j in (0, 4, 10):
                changed = expected[:j+1] + "".join(str(1-int(v)) for v in expected[j+1:])
                self.assertEqual(repeat(12, c, trial=j)[1], changed)

    def test_invalid(self):
        for ops in (["Z+"], ["A0+"], ["11"], ["11*"]):
            with self.assertRaises(ValueError):
                install(ops)
        with self.assertRaises(ValueError):
            install([], 2)
        with self.assertRaises(ValueError):
            repeat(3, trial=3)
        with self.assertRaises(ValueError):
            read(install(["10-"]), ["10-"])
