import itertools
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.scale.watch_head_scale import GLYPH, LAUNCH, TICK, Input, decode, replay, seed
from research.watch_head.rates.watch_head_rates import WORDS


class Scale(unittest.TestCase):
    def test_both_arrival_orders(self):
        for u, v in itertools.product(range(3), range(4)):
            c = Input(u, v)
            _, z = replay(c)
            self.assertEqual((z.first.u, z.first.v), (u+1, v))
            self.assertEqual(z.decision, u+1 == v)
            self.assertEqual(z.triple == "001", v//2 > (u+1)//2)
            self.assertEqual(z.pulse, (u+1) % 2 == v % 2)
            self.assertEqual(z.second.a-z.first.a, z.pulse)
            self.assertEqual(z.second.b-z.first.b, 1-z.pulse)
            self.assertEqual(z.write is None, v//2 > (u+1)//2)
            self.assertGreater(z.last.u, z.first.u)
            self.assertGreater(z.last.v, z.first.v)

    def test_full_values(self):
        cases = [replay(Input(3, v))[1] for v in (2, 4, 6)]
        self.assertEqual([z.first.bits for z in cases], [cases[0].first.bits]*3)
        self.assertEqual([z.second.bits for z in cases], [cases[0].second.bits]*3)
        self.assertEqual([z.pulse for z in cases], [1, 1, 1])
        self.assertEqual([z.triple for z in cases], ["100", "101", "001"])
        self.assertEqual([z.write for z in cases], [(0, 0), (1, 1), None])
        self.assertEqual(cases[1].at, cases[2].at)

    def test_same_length_different_signal(self):
        a, b = (replay(Input(1, v))[1] for v in (2, 3))
        self.assertEqual((a.triple, b.triple), ("101", "100"))
        self.assertEqual(a.at, b.at)
        self.assertEqual((a.second.a, b.second.a), (2, 1))
        self.assertEqual((a.second.b, b.second.b), (0, 1))

    def test_interventions(self):
        for c in (Input(0, 1), Input(1, 2, 2, 3, 0, "0101")):
            _, plain = replay(c)
            for bit in ("x", "y"):
                _, z = replay(c, flip=bit)
                self.assertEqual(plain.second, z.second)
                self.assertEqual((plain.triple, z.triple), ("101", "100"))
                self.assertEqual(plain.at, z.at)
                self.assertEqual(plain.write, (c.k, 1))
                self.assertEqual(z.write, (1-c.k, 0))

    def test_full_pair_edits(self):
        c = Input(1, 2)
        first = seed(c)
        time = LAUNCH-1
        lo = first.start+time
        _, (row,) = sample(first, [(time, lo, len(first.data)+2*c.source)])
        j = c.source-lo
        left = row[:j]
        for x, y in itertools.product("01", repeat=2):
            v = Row(left+x+y+row[j+2:], lo)
            t = -c.marker
            _, (sent, triple, pair) = sample(v, [
                (1, c.marker-17, c.source-c.marker+18),
                (t, -1, 3), (t+11, -6, 2)])
            self.assertEqual(sent[:18], f"{0x202c1+c.k:018b}"[::-1])
            self.assertNotIn("1", sent[18:-1])
            self.assertEqual(sent[-1], "1" if x+y == "00" else "0")
            self.assertEqual(triple, "10"+sent[-1])
            self.assertEqual(pair, sent[-1]*2)

    def test_read_from_above(self):
        c = Input(1, 2, 2, 3, 0, "0101")
        row = seed(c)
        cut = c.source-2*TICK-row.start
        lower = ("1"+GLYPH+"011")*100
        v = Row(lower+row.data[cut:], row.start+cut-len(lower), "0", row.right)
        self.assertEqual(decode(v), c.state)
        for a, b in itertools.product(WORDS, repeat=2):
            self.assertNotIn(GLYPH, (GLYPH+a+b)[1:])

    def test_python(self):
        c = Input(0, 1)
        self.assertEqual(replay(c)[1], replay(c, backend="python")[1])

    def test_validation(self):
        for args in ((-1, 1), (0, 0, -1), (0, 0, 0, 0, 2)):
            with self.assertRaises(ValueError):
                Input(*args)
        with self.assertRaises(ValueError):
            replay(Input(0, 1), flip="s")
        with self.assertRaises(ValueError):
            decode(Row("000"))
