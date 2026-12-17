import unittest
from itertools import product
from functools import reduce
from operator import xor

from research.transit.instruction.transit_instruction import ROOT, physical
from research.transit.lag.transit_lag import gate
from research.transit.sense.transit_sense import Receiver, advance, compile_receiver, difference, program, replay, source


class SenseTest(unittest.TestCase):
    def test_moment(self):
        # Exhaust all receiver words in each column up to source period eight.
        for n in range(3):
            src = source(n)
            t = len(src.phases)
            for j in range(1, t//2+1):
                d = t-j
                mask = difference(j)
                for k, row in enumerate(src.phases):
                    expected = sum(src.phases[(k+i) % t] & (mask >> i) & 1
                                   for i in range(j+1)) & 1
                    result = reduce(xor, (advance(Receiver(bits).seed(row) | 1, t) & 1
                                          for bits in product((0, 1), repeat=d)), 0)
                    self.assertEqual(result, expected)

    def test_pair(self):
        src = source(3)
        for k in range(16):
            for l in range(k+1, 16):
                if (l-k) % 8:
                    rx = compile_receiver(src, [k, l])
                    self.assertEqual(sum(rx.table(src, [k, l])), 1)
                    self.assertEqual(len(rx.bits), 8+((l-k) & (k-l)))
                else:
                    with self.assertRaises(ValueError):
                        compile_receiver(src, [k, l])

    def test_program(self):
        for n in range(1, 6):
            for m in range(n+1):
                for upper in (0, (1 << (n+1-m))-1):
                    rx, phases = program(n, m, upper)
                    src = source(n)
                    self.assertEqual(len(rx.bits), (1 << n)+(1 << m)-1)
                    table = rx.table(src, phases)
                    self.assertEqual(sum(table) % 2, 1)
                    for i in range(m):
                        for j in range(i+1, m):
                            context, left, right, sign = gate(table, i, j)
                            for u, v in product((0, 1), repeat=2):
                                w = context | u << i | v << j
                                self.assertEqual(table[w], sign ^ ((u ^ left) & (v ^ right)))

    def test_example(self):
        rx, phases = program(4, 3)
        self.assertEqual("".join(map(str, rx.bits)), "00010111101111110100100")
        self.assertEqual(rx.table(source(4), phases), (0, 1, 1, 1, 0, 1, 0, 1))

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        self.assertIn(replay(), ("scalar", "avx2", "avx512"))
        # Exercise the conservative common reset bound on a small instance.
        n, m = 1, 1
        rx, phases = program(n, m, 1)
        src = source(n)
        t = len(src.phases)
        period = t << (2*len(rx.bits))
        width = 2*len(rx.bits)+1-src.rays[-1]
        for k in phases:
            x = rx.seed(src.phases[k])
            seed = f"{x:0{width+2*(period+t)}b}"[::-1]
            _, rows = physical(seed, [t, period, period+t], width, "auto")
            self.assertEqual(rows, [advance(x, t), x, advance(x, t)])
