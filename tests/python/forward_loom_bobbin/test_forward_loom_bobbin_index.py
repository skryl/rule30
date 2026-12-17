"""Check the lookup against ordinary binary cyclic tag commands."""
from itertools import product
from unittest import TestCase

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE
from research.forward_loom_bobbin.index.forward_loom_bobbin_index import commands, compile_table, replay, spread


def words(n):
    return map("".join, product("01", repeat=n))


class IndexTest(TestCase):
    def test_every_binary_gate(self):
        for rows in words(4):
            for u in words(2):
                got, = replay(u, rows)
                self.assertEqual(got.head, rows[int(u[::-1], 2)])

    def test_half_adder(self):
        rows = ("00", "10", "10", "01")
        for bits in words(2):
            tape = compile_table(bits, rows)
            self.assertEqual(len(tape), 204)
            choice = {}
            for t, (_, w) in enumerate(SOURCE.states(tape, 2718)):
                if t in (2697, 2698, 2717, 2718):
                    choice[t] = w
            signals = replay(bits, rows)
            self.assertEqual(tuple(s.command for s in signals), (2697, 2717))
            self.assertEqual(sum(int(s.head) << j for j, s in enumerate(signals)),
                             bits.count("1"))
            for t, b, put in signals:
                self.assertEqual(choice[t][0], b)
                self.assertEqual(choice[t+1], choice[t][1:] + put)

    def test_rectangular_tables(self):
        for n in range(4):
            for r in (1, 3):
                for delay in (2, 3, 6):
                    rows = tuple(format((i*i+3) % (1 << r), f"0{r}b") for i in range(1 << n))
                    for bits in words(n):
                        got = replay(bits, rows, delay)
                        self.assertEqual(tuple(x.command for x in got), commands(n, r, delay))
                        self.assertEqual("".join(x.head for x in got), rows[int(bits[::-1] or "0", 2)])

    def test_symmetric_table(self):
        rows = ("00", "10", "01", "11", "00")
        for bits in words(4):
            got = replay(bits, rows, 7, weight=True)
            self.assertEqual(tuple(x.command for x in got), (22932, 23002))
            self.assertEqual("".join(x.head for x in got), rows[bits.count("1")])

    def test_encoding(self):
        self.assertEqual(spread("101", 1), "1001111")
        for n in range(4):
            for u in words(n):
                self.assertEqual(len(spread(u, 2)), 2*((1 << n)-1))
                self.assertEqual(spread(u, 2).count("1"), 2*int(u[::-1] or "0", 2))
        for u, rows, d in [("0", ["0"], 2), ("0", ["0", "1"], 1),
                            ("", [""], 3), ("1", ["10", "0"], 4),
                            ("x", ["0", "1"], 4), ("0", ["z", "0"], 2)]:
            with self.assertRaises(ValueError):
                compile_table(u, rows, d)
