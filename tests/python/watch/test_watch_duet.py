import itertools
import unittest

from research.watch.duet.watch_duet import (aligned, gates, CARRY, GENERATORS, SCRIPTS, WORDS, Layout, compose,
                        cyclic_rail, data, encode, inverse, measures, patch,
                        predicate, rail, replay)
from research.watch.program.watch_program import WALL


class Duet(unittest.TestCase):
    def test_compiler(self):
        self.assertEqual(len(SCRIPTS), 256)
        self.assertEqual(max(map(len, SCRIPTS.values())), 8)
        for digits in itertools.product("0123", repeat=4):
            f = "".join(digits)
            actual = "0123"
            for op in encode([f]):
                actual = compose(actual, GENERATORS[op])
            self.assertEqual(f, actual)
        self.assertEqual(encode([CARRY]), "TSS")
        self.assertEqual(measures("TSS"), (276, 790))
        self.assertEqual(measures("M"), (72, 224))

    def test_all_gate_pairs(self):
        self.assertEqual({gates(g, h) for g in range(16) for h in range(16)}, set(SCRIPTS))
        self.assertEqual(gates(3, 10), CARRY)
        for f in SCRIPTS:
            expanded = aligned([f])
            value = "0123"
            for g in expanded:
                value = compose(value, g)
            self.assertEqual(value, f)
            t = Layout.make("I"+encode(expanded), "")
            self.assertEqual((t.extent-t.origin) % 155, 0)

    def test_literals(self):
        z = (1 << 60)+54
        for i in range(4):
            self.assertEqual(data(i, z) ^ data(0, z), (i & 1) << 1 | (i >> 1) << 24)
            self.assertEqual(data(i, z, True), WORDS[i] | z << 42)
            y = replay(["0123"], initial=i, extra=z)
            self.assertEqual(y.visits[0].tick, 150)
            self.assertEqual(y.accumulator, ((3240, i & 1),))

    def test_generators(self):
        program = ["1230", "3102", "1013"]
        for i in range(4):
            for f in program:
                y = replay([f], initial=i, rounds=1, extra=0xA377)
                self.assertEqual(y.visits[-1].state, int(f[i]))

    def test_change(self):
        a = replay([CARRY], packed=True, initial=2)
        b = replay([CARRY], packed=True, initial=2, change=0)
        self.assertEqual(a.visits[0].high, 6672)
        self.assertEqual(a.visits[0].low, 6640)
        self.assertEqual(a.stable, 16780)
        self.assertEqual(b.first, 16721)
        self.assertEqual(a.accumulator, ((16720, 0),))
        self.assertEqual(b.accumulator, ((16720, 1),))

    def test_recurrent(self):
        a = replay([CARRY], initial=2, rounds=12)
        b = replay([CARRY], initial=2, rounds=12, change=4)
        self.assertEqual([v.state for v in a.visits], [2, 0, 1, 3]*3+[2])
        self.assertEqual(a.visits[:5], b.visits[:5])
        for j, (x, y) in enumerate(zip(a.visits[5:], b.visits[5:])):
            self.assertEqual(x.state ^ y.state, 1 << (j % 2))
            self.assertEqual(x.low, 4-276*(j+5))

    def test_station(self):
        x = replay(["1013"], "1?", initial=1, extra=0x19270)
        self.assertEqual(x.visits[-1].state, 0)
        self.assertEqual(x.first, x.accumulator[0][0]+101)
        self.assertEqual(predicate(10), "0101")
        self.assertEqual(replay([predicate(10)], initial=3).accumulator[0][1], 1)

    def test_cycle_equation(self):
        for s in ("M", "S", "TSS", "MMTS"):
            bits = cyclic_rail(s, 2300)
            self.assertEqual(inverse(s, bits), bits)

    def test_encoding(self):
        i, x = patch(["1230"], initial=2, packed=True)
        layout = Layout.make("T", "")
        self.assertEqual(i, 1+layout.origin-layout.extent)
        y = rail("T", size=layout.extent+155)
        self.assertEqual(y[:layout.extent], x[:layout.extent][::-1])
        self.assertEqual(y[layout.extent:], WALL)

    def test_bounds(self):
        for s in ["04", "0124", "xyz", "", "00000"]:
            with self.assertRaises(ValueError):
                encode([s])
        with self.assertRaises(ValueError):
            replay([CARRY], initial=4)
        with self.assertRaises(ValueError):
            replay([CARRY], rounds=0)
        with self.assertRaises(ValueError):
            replay([CARRY], initial=2, rounds=5, change=2)
