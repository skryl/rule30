from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair import (
    EXAMPLES, WEST, WORDS, install, normalize, read, window,
)


PAIRS = ("00", "01", "10", "11")


class TestPair(TestCase):
    def test_all_tables(self):
        self.assertEqual(len(WORDS), 256)
        for symbols in product("0123", repeat=4):
            table = "".join(symbols)
            self.assertEqual(len(WORDS[table]), 8)
            base = install([table])
            self.assertEqual((base.left, base.right, len(base.data) % 20), (WEST, "0", 0))
            for i, p in enumerate(PAIRS):
                row = install([table], p)
                self.assertEqual(row.start, base.start)
                self.assertEqual(int(row.data, 2) ^ int(base.data, 2),
                                 (int(p[0]) << 18) | (int(p[1]) << 9))
                self.assertEqual(read(row, 1)[1], (p, PAIRS[int(table[i])]))

    def test_named(self):
        self.assertEqual(window(0), (70, -41, 2))
        self.assertEqual(window(4), (2086, -1013, 2))
        ops = "xor-h xor-b swap and-b flip-b or-h clear-b flip-h".split()
        row = install(ops, "10")
        expected = tuple("10 11 01 10 00 10 11 01 00".split())
        self.assertEqual(read(row, 8)[1], expected)
        self.assertEqual(read(row, 8, backend="python")[1], expected)

    def test_programs(self):
        rng = Random(747)
        programs = [[], list(EXAMPLES), ["xor-h", "xor-b"]*10]
        programs.extend(rng.choices(tuple(WORDS), k=13) for _ in range(3))
        for ops in programs:
            for p in PAIRS:
                row = install(ops, p)
                states = [p]
                for op in ops:
                    q = normalize(op)[int(states[-1], 2)]
                    states.append(PAIRS[int(q)])
                self.assertEqual(read(row, len(ops))[1], tuple(states))
                self.assertEqual(read(row, len(ops)//2)[1], tuple(states[:1+len(ops)//2]))

    def test_reject(self):
        for bad in ("000", "0342", "reset-any"):
            with self.assertRaises(ValueError):
                install([bad])
        with self.assertRaises(ValueError):
            install([], "12")
        with self.assertRaises(ValueError):
            read(install([]), -1)
        with self.assertRaises(ValueError):
            window(-1)
