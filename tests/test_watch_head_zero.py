import itertools
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.zero.watch_head_zero import Gate, parse, power, replay, tape


class ZeroField(unittest.TestCase):
    def test_chain(self):
        for d, a, b, x, y in itertools.product(range(2), repeat=5):
            gs = [Gate(a, str(x)), Gate(b, str(y))]
            _, (u, v) = replay(gs, d)
            first = a ^ (d & (1-x))
            self.assertEqual((u.tick, u.site, u.kept), (32, 36, 4))
            self.assertEqual((v.tick, v.site, v.kept), (34, 34, 0))
            self.assertEqual((u.result, v.enable), (first, first))
            self.assertEqual(u.site-u.tick, 2*(v.tick-u.tick))
            self.assertEqual(v.result, b ^ (first & (1-y)))

    def test_repeating(self):
        for target, control, enable in itertools.product(range(2), repeat=3):
            g = Gate(target, str(control))
            self.assertEqual(len(tape([g])), 4)
            self.assertEqual(power(5), 8)
            replay([g], enable, rounds=10, backend="python")

    def test_field(self):
        for word in itertools.product("01", repeat=7):
            g = Gate(int(word[0]), "".join(word[1:]))
            for d in (0, 1):
                _, (e,) = replay([g], d, reserve="101")
                self.assertEqual((e.tick, e.site, e.kept), (512, 515, 3))
                self.assertEqual(e.result, g.target ^ (d & (int(g.field) == 0)))

    def test_arbitrary_exterior(self):
        for d, a, b in itertools.product(range(2), repeat=3):
            g = Gate(a, "0"+str(b)+"00")
            row = Row(g.pad("110")+str(d)+"11100", left="110", right="1011")
            t = g.wait("110")
            _, cells = sample(row, [(t, t, 4)])
            self.assertEqual(cells, ["110"+str(g.apply(d))])

    def test_preparation(self):
        self.assertEqual(tape([parse("101")]), "10010000")
        self.assertEqual(tape([parse("1")]), "1000")
        with self.assertRaises(ValueError):
            replay([Gate(1, "0")]*3)
        with self.assertRaises(ValueError):
            replay([Gate(1, "00")]*2, rounds=2)
        with self.assertRaises(ValueError):
            parse("3")
        with self.assertRaises(ValueError):
            parse("10x")
        with self.assertRaises(ValueError):
            replay([])
