import itertools
import unittest

from research.compass_growth.counter_line.compass_growth_counter_line import apply, encode, trace
from research.compass_growth.counter_rates.compass_growth_counter_rates import (
    FLIP, HALT, KEEP, MACHINE, PHASES, check_source, label, legs, pack, replay, script, unpack,
)
from research.general.orbits.orbits import EXE
from research.two_ray.overview.two_ray import State, validate


def abstract(ps, b, flip=None):
    values = []
    for t, pins in enumerate(ps):
        b ^= int(t == flip)
        values.append(b)
        b = apply(pins, b)
    return (*values, b)


class TestRates(unittest.TestCase):
    def test_machine_and_register_semantics(self):
        self.assertEqual(len(PHASES), 17)
        self.assertEqual(HALT, 34)
        validate(MACHINE, State(0, 1, 1))
        for x, y, b in itertools.product(range(33), range(3), range(2)):
            ps = script(x, y)
            self.assertLessEqual(len(ps), 19*x+y+5)
            wire = abstract(ps, b)
            states = check_source(x, y, b, ps, wire)
            self.assertEqual(wire[-1], b ^ (y % 2) ^ (x.bit_count() % 2))
            self.assertEqual(states[-1].step(MACHINE), states[-1])
            self.assertEqual(len(states)-1, tuple(legs(x, y))[-1].end)
            for g in legs(x, y):
                v = wire[g.start]
                self.assertEqual(states[g.start], State(label("send", v), g.n, 0))
                self.assertEqual(states[g.peak], State(label("first", v), 0, (1+2*v)*g.n))
                self.assertEqual(wire[g.end], v ^ g.n % 2)
                for q in range(g.n+1):
                    i = g.peak+3*q+q//2
                    self.assertEqual(states[i][1:], (q//2, (1+2*v)*(g.n-q)))
                    self.assertEqual(ps[i], FLIP if q == g.n else KEEP)
                    self.assertEqual(wire[i+1], v ^ int(q == g.n))

    def test_alternating(self):
        for r in range(10):
            x = 2**r-1
            wire = abstract(script(x, 3), 1)
            self.assertEqual([wire[g.start] for g in legs(x, 3)], [i % 2 for i in range(r+1)])

    def test_one_changed_site_at_launch(self):
        x, y = 3, 0
        ps = script(x, y)
        a, b = encode(ps, 0), encode(ps, 1)
        self.assertEqual(a.data[:-1], b.data[:-1])
        self.assertNotEqual(a.data[-1], b.data[-1])
        for bit in (0, 1):
            w = pack(x, y, bit)
            self.assertEqual(unpack(w), (x, y, bit))
            r, states = replay(w, "python")
            self.assertEqual(r.first, None if bit else r.deadline)
            self.assertEqual(states[15].y, 9 if bit else 3)

    def test_rerouted_second_payment(self):
        word = pack(7, 1, 0)
        natural, states = replay(word, "python")
        alternate, other = replay(word, "python", flip=57)
        self.assertEqual(natural.first, 20090)
        self.assertIsNone(alternate.first)
        self.assertEqual(states[:57], other[:57])
        self.assertEqual(states[57], State(label("send", 0), 3, 0))
        self.assertEqual(other[57], State(label("send", 1), 3, 0))
        self.assertEqual([states[g.peak].y for g in legs(7, 1)], [21, 3, 3, 0])
        self.assertEqual([other[g.peak].y for g in legs(7, 1)], [21, 9, 1, 0])
        self.assertEqual(natural.values[57:], tuple(1-v for v in alternate.values[57:]))

    def test_every_site_sensitive(self):
        ps = script(1, 0)
        original = trace(ps, 1, "python")
        for t in range(len(ps)+1):
            r = trace(ps, 1, "python", flip=t)
            self.assertEqual(r.values[:t], original.values[:t])
            self.assertEqual(r.values[t:], tuple(1-v for v in original.values[t:]))
            self.assertIsNone(r.first)

    def test_binary_input(self):
        for x, y, b in itertools.product((0, 4, 1234), (0, 1, 37), range(2)):
            self.assertEqual(unpack(pack(x, y, b)), (x, y, b))
        for bad in ("", "0", "1011", "0110", "z"):
            with self.assertRaises(ValueError):
                unpack(bad)
        with self.assertRaises(ValueError):
            pack(0, -1, 0)
        with self.assertRaises(ValueError):
            replay(pack(1, 1, 0), "python", 3)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        w = pack(3, 2, 0)
        for t in (None, 3):
            a, b = replay(w, flip=t), replay(w, "python", t)
            self.assertEqual((a[0].values, a[0].first, a[1]), (b[0].values, b[0].first, b[1]))
