import itertools
import unittest

from research.compass_growth.counter_line.compass_growth_counter_line import apply, encode
from research.compass_growth.counter_switch.compass_growth_counter_switch import (
    OPS, PARITY, check_source, compile_line, pack, replay, source, unpack,
)
from research.general.orbits.orbits import EXE
from research.two_ray.overview.two_ray import validate, State


def abstract(pins, b, flip):
    values = []
    for t, gate in enumerate(pins):
        b ^= int(t == flip)
        values.append(b)
        b = apply(gate, b)
    return (*values, b)


class TestSwitch(unittest.TestCase):
    def test_all_two_phase_programs(self):
        images = tuple(itertools.product(range(2), repeat=3))
        for first, op, second in itertools.product(images, OPS, images):
            table = (("decX", *first), (op, *second))
            machine = source(table)
            validate(machine, State(0, 0, 0))
            for x, y in ((0, 0), (1, 0), (2, 1), (1, 2)):
                ps = compile_line(table, x, y)
                self.assertEqual(len(ps), 2*(x+y+3)+1)
                for b, flip in itertools.product(range(2), (None, 1, len(ps)-3)):
                    values = abstract(ps, b, flip)
                    states = check_source(table, x, y, b, values, flip)
                    self.assertEqual(states[-1].pc == 4, not values[-1])
                    for i, c in enumerate(states[:-1]):
                        if i+1 != flip:
                            self.assertEqual(c.step(machine), states[i+1])

    def test_one_initial_site(self):
        ps = compile_line(PARITY, 3, 0)
        low, high = encode(ps, 0), encode(ps, 1)
        self.assertEqual(low.data[:-1], high.data[:-1])
        self.assertNotEqual(low.data[-1], high.data[-1])
        for b in (0, 1):
            w = pack(PARITY, 3, 0, b)
            self.assertEqual(unpack(w), (PARITY, 3, 0, b))
            r, states = replay(w, "python")
            self.assertEqual(r.values[:7], (b, 1-b, 1-b, b, b, 1-b, 1-b))
            self.assertEqual(states[0], State(b, 3, 0))
            self.assertEqual(r.first, r.deadline if b else None)

    def test_two_register_causal_boundary(self):
        word = pack(PARITY, 5, 2, 1)
        base, states = replay(word, "python")
        self.assertIsNone(base.first)
        self.assertEqual(base.values[:5], (1, 0, 0, 1, 0))
        for t in (1, 3, 4, 5, 8, 18):
            r, edited = replay(word, "python", flip=t)
            self.assertEqual(r.values[:t], base.values[:t])
            self.assertNotEqual(r.values[t], base.values[t])
            self.assertEqual(edited[t], states[t]._replace(pc=states[t].pc ^ 1))
            self.assertEqual(r.first, 4415 if t >= 4 else None)
        with self.assertRaises(ValueError):
            replay(word, "python", flip=19)

    def test_comparison_and_parity(self):
        for x, y in itertools.product(range(6), repeat=2):
            for b in (0, 1):
                ps = compile_line(PARITY, x, y)
                verdict = b == x % 2 if y == 0 else max(x-y, 0) % 2 == 0
                for t in range(len(ps)-2):
                    values = abstract(ps, b, t)
                    self.assertEqual(not values[-1], verdict ^ (t >= 2*y))

    def test_after_halt_candidate(self):
        w = pack(PARITY, 0, 2, 0)
        base, states = replay(w, "python")
        self.assertEqual(states[1], State(4, 0, 2))
        self.assertEqual(base.first, base.deadline)
        trial, edited = replay(w, "python", 4)
        self.assertEqual(edited[4], State(1, 0, 0))
        self.assertIsNone(trial.first)

    def test_inc_loop_and_header_override(self):
        table = (("incY", 1, 0, 1), ("incY", 0, 1, 0))
        self.assertEqual(source(table)[0], ("decX", 3, 4))
        w = pack(table, 2, 1, 1)
        self.assertEqual(unpack(w), (table, 2, 1, 1))
        r, states = replay(w, "python")
        self.assertIsNone(r.first)
        self.assertEqual(states[4], State(1, 0, 3))
        self.assertGreater(states[-1].y, 3)

    def test_bad_inputs(self):
        for word in ("", "0", ".", "001", "1001"):
            with self.assertRaises(ValueError):
                unpack(word)
        for table in ((), (("incX", 0, 1, 1),), (("decX", 0, 2, 1),)):
            with self.assertRaises(ValueError):
                pack(table, 0, 1, 1)
        with self.assertRaises(ValueError):
            pack(PARITY, 0, 0, 3)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        w = pack(PARITY, 4, 1, 0)
        a, b = replay(w, flip=2), replay(w, "python", 2)
        self.assertEqual((a[0].values, a[0].first, a[1]), (b[0].values, b[0].first, b[1]))
