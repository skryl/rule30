from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_meter import (
    EXAMPLE, clock, install, read, record, window, words,
)


PAIRS = ("00", "01", "10", "11")


def result(ops, p="00"):
    counter = 0
    yield p, counter
    for op in ops:
        b, h = map(int, p)
        counter += int(op[1+2*b+h])-1
        p = f"{h}{1-b}" if op[0] == "R" else f"{1-h}{b}"
        yield p, counter


class TestPairMeter(TestCase):
    def test_every_instruction(self):
        self.assertEqual(len(set(words())), 162)
        for symbols in product("LR", "012", "012", "012", "012"):
            op = "".join(symbols)
            self.assertEqual(len(record(op)), 1854)
            base = install([], repeat=[op])
            self.assertEqual((len(base.data), base.start, len(base.left), base.right),
                             (108, -107, 1854, "0"))
            for p in PAIRS:
                row = install([], p, repeat=[op])
                self.assertEqual(row.left, base.left)
                self.assertEqual(int(row.data, 2) ^ int(base.data, 2),
                                 (int(p[0]) << 18) | (int(p[1]) << 9))
                self.assertEqual(read(row, 1)[1], tuple(result([op], p)))

    def test_recover_from_negative(self):
        self.assertEqual(window(0, 0), (77, -41))
        row = install(EXAMPLE)
        data = tuple(result(EXAMPLE))
        self.assertEqual(read(row, 8)[1], data)
        self.assertEqual(read(row, 8, backend="python")[1], data)
        self.assertEqual([k for _, k in data], [0, 1, 2, 1, 0, -1, 0, 1, 0])
        signal = clock(row, 8)[1]
        self.assertEqual(signal[:5]+signal[6:], "10001101")

    def test_periodic(self):
        rng = Random(1854)
        ops = ["".join([rng.choice("LR"), *rng.choices("012", k=4)]) for _ in range(8)]
        repeat = ["L2222", "R0000", "L2011"]
        for p in PAIRS:
            row = install(ops, p, repeat=repeat)
            self.assertEqual(len(row.left), 3*1854)
            expected = tuple(result(ops+repeat*4, p))
            self.assertEqual(read(row, 20)[1], expected)
            for (_, k), flag in zip(expected, clock(row, 20)[1]):
                if k >= 0:
                    self.assertEqual(flag, str(int(k == 0)))

    def test_invalid(self):
        for op in ["2002", "R1003", "", "T0100"]:
            with self.assertRaises(ValueError):
                install([op])
        with self.assertRaises(ValueError):
            install([], "12")
        with self.assertRaises(ValueError):
            install([], repeat=[])
        for f in [read, clock]:
            with self.assertRaises(ValueError):
                f(install([]), -1)
        with self.assertRaises(ValueError):
            window(0, -1)
