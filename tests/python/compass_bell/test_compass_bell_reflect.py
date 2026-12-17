from itertools import product
from unittest import TestCase, skipUnless

from research.hidden_tile.balance.hidden_tile_balance import PIN

from research.compass_bell.reflect.compass_bell_reflect import budget, encode, extract, lengths, packets, rank, replay, route, source, walk
from research.general.rule30.rule30 import words


class TestBellReflect(TestCase):
    def test_all_short_records(self):
        for size in range(1, 4):
            for trail in product("01", repeat=4*size):
                tape = "".join(a+b+"0"+c+d+"0" for a, b, c, d in zip(*[iter(trail)]*4))[:-1]+"1"
                mark, waves = source(tape)
                first = extract(tape)
                self.assertEqual(waves[0], (len(tape), first))
                m, n = lengths(tape)
                directions = route(tape)
                self.assertEqual((directions.count("1"), directions.count("0")), (m, n))
                self.assertEqual(m+n, 1+len(first))
                self.assertEqual(m-n, rank(first))
                self.assertEqual(mark is None, m == n)
                for (step, x), (after, y) in zip(waves, waves[1:]):
                    self.assertEqual(rank(x) % 2, 0)
                    self.assertEqual(rank(y), rank(x)//2)
                    self.assertEqual(after-step, 3*(len(x)+1))
                    self.assertEqual(y, "".join(s for i, s in enumerate(x) if s == "D" or i % 2))
                if mark is not None:
                    step, x = waves[-1]
                    self.assertEqual(rank(x) % 2, 1)
                    self.assertEqual(mark, step+3*len(x)+2)
                    self.assertLess(mark, budget(len(tape)))

    def test_walk(self):
        for bits in words(10):
            tape = walk(bits)
            self.assertEqual(lengths(tape), (1+2*bits.count("1"), 1+len(bits)))
            self.assertEqual(source(tape)[0] is None, bits.count("1") == bits.count("0"))


    def test_rule30(self):
        for tape in ("000001", "010001", "010111", walk("1010"), walk("001000"), walk("111101")):
            for compact in (False, True):
                t = replay(tape, compact=compact)
                s = replay(tape, "python", compact=compact)
                self.assertEqual((t.first, t.mark), (s.first, s.mark))
                self.assertEqual(t.first is None, t.mark is None)
                if t.mark is not None and not compact:
                    self.assertGreaterEqual(t.first, 2*t.mark)

    def test_encoder_loses_order(self):
        self.assertEqual(encode(walk("1100")), encode(walk("1010")))
        self.assertNotEqual(source(walk("1100")), source(walk("1010")))

    def test_different_clocks(self):
        t = replay(walk("111101"))
        self.assertEqual((t.mark, t.first), (194, 1321))
        self.assertEqual([rank(x) for _, x in t.waves], [4, 2, 1])

    @skipUnless(PIN.is_file(), "build hidden_tile_pin for physical packet comparisons")
    def test_packets(self):
        for bits, literal in (("0", False), ("10", False), ("000101", True), ("010001", True)):
            _, mark, data = packets(bits, literal=literal)
            self.assertEqual(bool(data.hits), mark is not None)

    @skipUnless(PIN.is_file(), "build hidden_tile_pin for direct packet comparisons")
    def test_direct(self):
        for steps, first in (("", None), ("00", 29784), ("01", None), ("11", 32486)):
            _, _, result = packets(steps, direct=True)
            self.assertEqual(result.first, first)
        for record in ("000001", "010001", "010101"):
            _, mark, result = packets(record, literal=True, direct=True)
            self.assertEqual(result.first is None, mark is None)

    def test_reject(self):
        for invalid in ("", "001", "000000", "000001000001", "001001", "a00001", "0000010"):
            with self.assertRaises(ValueError):
                encode(invalid)
        with self.assertRaises(ValueError):
            walk("x")
