from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity import balanced as b
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row
from research.two.barrington import two_barrington


class BalancedTest(TestCase):
    def test_balance_and_group(self):
        generators = {}
        for op, word in b.BLOCKS.items():
            self.assertEqual((len(word), word.count("Y"), len(b.RAW[op])), (20, 5, 20440))
            result = [b.act(word, i) for i in range(5)]
            self.assertEqual({t for _, t in result}, {1227})
            generators[op] = tuple(i for i, _ in result)
        identity = tuple(range(5))
        self.assertEqual(generators["I"], identity)
        seen, todo = {identity}, [identity]
        while todo:
            s = todo.pop()
            for g in generators.values():
                nxt = tuple(g[i] for i in s)
                if nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        self.assertEqual(len(seen), 60)
        rename = [0, 1, 3, 2, 4]
        for ops, target in zip(b.CYCLES, two_barrington.CYCLES, strict=True):
            word = "".join(b.BLOCKS[op] for op in ops)
            for i in range(5):
                self.assertEqual(b.act(word, rename[i]), (rename[target[i]], len(ops)*1227))

    def test_compiler(self):
        for bits in product((0, 1), repeat=4):
            x, y, z, t = bits
            high = {k for k, bit in zip("xyzt", bits) if bit}
            for expr, value in (("0", 0), ("1", 1), ("x", x), ("~y", 1-y),
                                ("(x&y)|(~z&t)", (x & y) | ((1-z) & t)),
                                ("~(x|~y)&(z|~t)", ((1-x) & y) & (z | (1-t))),
                                ("(1 & x) | (y & 0)", x)):
                self.assertEqual(b.compile_formula(expr).oracle(high), value)
        one = b.compile_formula("1")
        self.assertEqual((one.tick, one.cells, one.predict(set())[1]), (2, 12, 1))

    def test_wiring(self):
        p = b.compile_formula("a&b")
        rows = [cone(p.row(set(a)), p.site-p.tick, p.site+p.tick+1)
                for a in ("", "a", "b", "ab")]
        self.assertEqual(len(rows[0]), 2*p.tick+1)
        columns = set(map("".join, zip(*rows, strict=True)))
        self.assertLessEqual(columns, {"0000", "1111", "0101", "1010", "0011", "1100"})
        self.assertTrue(columns & {"0101", "1010"})
        self.assertTrue(columns & {"0011", "1100"})

    @skipUnless(EXE.is_file(), "build orbit_fast for the large raw light cones")
    def test_explicit_binary_prediction(self):
        # Discard the circuit and feed a standalone 2t+1 bit word to Rule 30.
        p = b.compile_formula("a&b")
        for a in ("", "a", "b", "ab"):
            word = cone(p.row(set(a)), p.site-p.tick, p.site+p.tick+1)
            _, [result] = sample(Row(word, -p.tick), [(p.tick, 0, 1)])
            self.assertEqual(result, "1" if a == "ab" else "0")
