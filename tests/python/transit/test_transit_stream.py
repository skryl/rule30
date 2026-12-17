import unittest
from itertools import product
from random import Random

from research.transit.instruction.transit_instruction import ROOT
from research.transit.stream.transit_stream import (GROUND, PERIOD, action, advance, compile_tape, deep,
                            feed, pair, periodic, prepend, seed, states, stream)


class StreamTest(unittest.TestCase):
    def test_all_local_inputs(self):
        for s in (*range(1, 12), 51, 100):
            t = s+2
            p = 2*t-1
            for eighth, data, command, tail in product(range(8), range(4), range(4), range(4)):
                init = int(f"{eighth:03b}{data:02b}1" + "0"*(p-3) +
                           f"{command:02b}{tail:02b}", 2)
                x = int(f"{init:0{p+7}b}"[::-1], 2)
                y = advance(x, t)
                self.assertEqual(pair(y, 3), action(data, command, s))
                self.assertEqual(y & 7, advance(x & 63, t) & 7)

    def test_latch_release(self):
        for s in range(12):
            for z, v, b, c in product(range(2), repeat=4):
                x = z | v << 1 | (1 | c << 1 | b << 2) << (2*s+3)
                for t in range(1, s+3):
                    x = x >> 2 ^ (x >> 1 | x)
                    if t <= s+1:
                        self.assertEqual(x & 1, z | v)
                        self.assertEqual(x >> 1 & 1, v ^ (t == s+1))
                d = c ^ (s & 1)
                self.assertEqual(x & 3, ((b ^ (s & 1) ^ (d & v)) << 1) | d)

    def test_inverse_sync(self):
        states_ = set(range(256))
        for i in range(97, 119):
            states_ = {feed(z, GROUND >> i & 1) for z in states_}
        self.assertEqual(states_, {15})
        self.assertEqual(prepend(3, GROUND, PERIOD), GROUND)
        rng = Random(30)
        records = tuple(rng.randrange(4) for _ in range(9))
        for k in range(10):
            width = PERIOD*k
            tail = compile_tape(records[:k]) | periodic(2*PERIOD) << width
            for data in range(4):
                loaded = prepend(data, tail, width+2*PERIOD)
                self.assertEqual(loaded >> (width+PERIOD), GROUND)

    def test_encoded_programs(self):
        for rs in product(range(4), repeat=3):
            for c in range(4):
                left = PERIOD*4
                x = int(seed(rs, c, left, 80)[::-1], 2)
                for k, q in enumerate(states(rs, c, 8)):
                    self.assertEqual(pair(x, left-7*k), q)
                    x = advance(x, 4)

    def test_branch(self):
        rs = (1, 3, 1, 3, 1, 3, 1, 0)
        for c in range(4):
            output = states(rs, c, 23)[len(rs):]
            self.assertEqual(output, [0, 3]*8 if c else [1]*16)

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        backends = ("scalar", "avx2", "avx512")
        for c in range(4):
            self.assertIn(stream((1, 3, 1, 3, 1, 3, 1, 0), c, 50, "auto"), backends)
        self.assertIn(deep(), backends)
