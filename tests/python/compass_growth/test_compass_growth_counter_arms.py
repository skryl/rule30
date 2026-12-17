import itertools
import unittest

from research.compass_growth.counter_arms.compass_growth_counter_arms import (
    OPS, RACE, check_source, compile_line, offsets, pack, replay, source, span, unpack,
)
from research.compass_growth.counter_line.compass_growth_counter_line import apply, encode
from research.general.orbits.orbits import EXE
from research.two_ray.overview.two_ray import State, validate


def abstract(ps, bit, flip=None):
    values = []
    for t, pins in enumerate(ps):
        bit ^= int(t == flip)
        values.append(bit)
        bit = apply(pins, bit)
    return (*values, bit)


class TestArms(unittest.TestCase):
    def test_all_balanced_words_of_width_three(self):
        low = [(("decX", 0, 0), (a, 0, 0), (b, 0, 0)) for a, b in itertools.product(OPS[1:], repeat=2)]
        high = [tuple((op, 0, 0) for op in ops) for ops in itertools.product(OPS, repeat=3)]
        total = 0
        for a, b in itertools.product(low, high):
            if offsets(a) != offsets(b):
                continue
            for l, r, u, v in itertools.product(range(2), repeat=4):
                arms = a[:2]+((a[2][0], l, r),), b[:2]+((b[2][0], u, v),)
                machine = source(arms)
                validate(machine, State(0, 0, 0))
                total += 1
                for x, y in ((0, 1), (2, 0), (3, 2)):
                    ps = compile_line(arms, x, y)
                    for bit, flip in ((0, None), (1, None), (1, 3)):
                        wire = abstract(ps, bit, flip)
                        states = check_source(arms, x, y, bit, wire, flip)
                        self.assertEqual(states[-1].pc == 6, not wire[-1])
        self.assertEqual(total, 27*16)

    def test_arms_and_handoff(self):
        word = pack(RACE, 5, 2, 0)
        self.assertEqual(unpack(word), (RACE, 5, 2, 0))
        trial, states = replay(word, "python")
        alt, edited = replay(word, "python", flip=4)
        self.assertIsNone(trial.first)
        self.assertEqual(alt.first, 4415)
        self.assertEqual(states[:4], edited[:4])
        self.assertEqual(states[4], State(0, 3, 0))
        self.assertEqual(edited[4], State(1, 3, 0))
        self.assertEqual(states[5], State(2, 2, 0))
        self.assertEqual(edited[5], State(3, 3, 0))
        self.assertEqual(states[6], State(1, 2, 0))
        self.assertEqual(edited[6], State(0, 2, 0))
        self.assertEqual(trial.values[4:11], (0, 0, 1, 1, 0, 0, 1))

    def test_race_every_boundary(self):
        for x, y, b in itertools.product(range(6), range(6), range(2)):
            ps = compile_line(RACE, x, y)
            verdict = (not b if x == 0 else b == x % 2 if y == 0 else max(x-y, 0) % 2 == 0)
            self.assertEqual(not abstract(ps, b)[-1], verdict)
            for n in range(x+y+3):
                self.assertEqual(not abstract(ps, b, 2*n)[-1], verdict ^ (n >= min(x, y)))

    def test_arbitrarily_far_midpoints(self):
        for n in (1, 3, 8, 50):
            arms = span(n)
            ps = compile_line(arms, n+3, n+1)
            for b in (0, 1):
                values = abstract(ps, b)
                states = check_source(arms, n+3, n+1, b, values)
                self.assertEqual(states[n], State(2*n+b, n+3 if b else 3, 1 if b else n+1))
                self.assertEqual((states[2*n].x, states[2*n].y), (3, 1))

    def test_temporary_increment_on_either_counter(self):
        arms = ((("decX", 0, 0), ("incY", 0, 0), ("decY", 1, 0)),
                (("incX", 0, 0), ("decX", 0, 0), ("decX", 0, 1)))
        ps = compile_line(arms, 3, 1)
        self.assertEqual(offsets(arms[0]), offsets(arms[1]))
        self.assertEqual(encode(ps, 0).data[:-1], encode(ps, 1).data[:-1])
        a, low = replay(pack(arms, 3, 1, 0), "python")
        b, high = replay(pack(arms, 3, 1, 1), "python")
        self.assertEqual(low[1], State(2, 2, 1))
        self.assertEqual(high[1], State(3, 4, 1))
        self.assertEqual(low[2], State(4, 2, 2))
        self.assertEqual(high[2], State(5, 3, 1))
        self.assertEqual(a.first is None, b.first is not None)

    def test_exit_during_a_word(self):
        w = pack(span(2), 1, 1, 0)
        r, states = replay(w, "python")
        self.assertEqual(states[2], State(8, 0, 1))
        self.assertEqual(r.first, r.deadline)
        _, other = replay(w, "python", flip=4)
        self.assertEqual(other[4], State(1, 0, 0))

    def test_validation(self):
        for word in ("", "1", "0", "1010", "no"):
            with self.assertRaises(ValueError):
                unpack(word)
        for pair in (((), ()), (RACE[0], RACE[1][:1]), (RACE[1], RACE[0]),
                     (RACE[0], (("incX", 0, 0), ("decY", 1, 0)))):
            with self.assertRaises(ValueError):
                pack(pair, 1, 0, 1)
        for flip in (-1, 1, 14):
            with self.assertRaises(ValueError):
                replay(pack(RACE, 1, 1, 1), "python", flip)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        w = pack(RACE, 3, 2, 1)
        for t in (2, 4):
            a, b = replay(w, flip=t), replay(w, "python", t)
            self.assertEqual((a[0].values, a[0].first, a[1]), (b[0].values, b[0].first, b[1]))
