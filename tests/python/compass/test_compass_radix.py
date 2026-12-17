from itertools import product
from unittest import TestCase

from research.compass.chime.compass_chime import Line, decode, encode, phase, span
from research.compass.gray.compass_gray import Words, state
from research.compass.radix.compass_radix import (active, compare, modulus, observe, pair, path, program_for,
                           rank, recover, replay, setting, start)
from research.general.orbits.orbits import sample


class TestCompassRadix(TestCase):
    def test_program_and_count(self):
        for program in product(range(5), repeat=3):
            configured = tuple(setting(program, j) for j in range(3))
            for c in range(48):
                n = rank(program, c)
                total, actual = recover(n, len(program))
                self.assertEqual((total, actual[:3]), (c, configured))
                trace = path(n)
                k = trace[-1]
                v = n ^ ((2 << k)-1)
                self.assertEqual(v, rank(program, c+1))
                self.assertLess(n, v)
                delay = sum((33+16*j) << j for j in trace[:-1])
                self.assertEqual(phase(v)-phase(n), 2*delay+span(k, False))
                for i in range(4):
                    self.assertEqual(k >= start(i), (c+1) % modulus(program, i) == 0)

    def test_programmed_loop(self):
        for b in (0, 1, 2, 4, 6, 10, 16, 30):
            for y in (0, b//2, b):
                u = Words(79, y)
                program, c = program_for(b, u)
                self.assertEqual(modulus(program, b+1), b+1)
                for i in range(2*b+3):
                    n = rank(program, c+i)
                    high, low = divmod(c+i, b+1)
                    self.assertEqual(pair(n, b+1), Words(high, b-low))
                    self.assertEqual(path(n)[-1] >= start(b+1), low == b)

    def test_block_boundaries(self):
        for i in range(64):
            for j in range(start(i), start(i+1)-1):
                self.assertTrue(active(j))
            self.assertFalse(active(start(i+1)-1))

    def test_chains(self):
        for program in ((), (0, 1), (2, 1, 2, 5, 3)):
            for i in range(len(program), len(program)+6):
                m = i+2
                gap = modulus(program, i)
                c = gap*(m+2)-1
                for j in range(m):
                    self.assertEqual(path(rank(program, c+gap*j))[-1], start(i)+m-1-j)
                    if gap > 1:
                        for s in (1, gap//2, gap-1):
                            self.assertLess(path(rank(program, c+gap*j+s))[-1], start(i))

    def test_two_programs(self):
        _, a = replay((0,), steps=3)
        _, b = replay((1,), steps=6)
        for j in (0, 2):
            left, right = a[j], b[2*j]
            self.assertEqual(left[0].tick, right[0].tick)
            self.assertEqual(left[1]+2, right[1])
            self.assertEqual(phase(right[1])-phase(left[1]), 98)
            self.assertEqual((left[0].stages[0].peer, right[0].stages[0].peer), (1, 0))
        self.assertEqual((a[0][0].path, b[0][0].path), ((0, 1, 3), (0,)))
        self.assertEqual((a[0][0].next_tick, b[0][0].next_tick), (16608, 1056))
        self.assertEqual((a[2][0].tick, b[4][0].tick), (49664, 49664))

    def test_complete_patches(self):
        for program in ((), (0,), (1,)):
            n, v = rank(program, 0), rank(program, 1)
            initial, expected = encode(state(n)), encode(state(v))
            self.assertEqual(decode(initial, 0), (state(n), ""))
            t = observe(Line(state(n))).next_tick
            _, (bits,) = sample(initial, [(t, t+expected.start-1, len(expected.data)+2)])
            self.assertEqual(bits, "0"+expected.data+"0")

    def test_single_edit(self):
        _, result = compare()
        self.assertEqual((result.edit, result.intermediate), ((59808, 59779), 2))
        self.assertEqual(result.written.path, (0, 2, 3, 5))
        self.assertEqual((result.read.tick, result.read.next_tick), (96160, 112576))
        self.assertEqual((result.read.path, result.read.stages[-1].peer), ((4,), 0))
        self.assertEqual((result.altered.peer, result.altered.promote), (1, 1))
        self.assertEqual(result.excluded_through, 128992)

    def test_mixed_orbit(self):
        _, events = replay((1, 2), steps=12)
        for c, (event, n, v) in enumerate(events):
            u = pair(n, 2)
            self.assertEqual(event.path[-1] >= start(2), u.y == 0)
            self.assertEqual(pair(v, 2), Words((c+1)//6, 5-(c+1) % 6))

    def test_validation(self):
        for call in (lambda: start(-1), lambda: active(-1), lambda: rank((), -1),
                     lambda: rank((-1,), 0), lambda: recover(-1), lambda: recover(5),
                     lambda: replay(steps=0), lambda: compare(gap=0), lambda: compare(value=0),
                     lambda: program_for(1, Words(0, 2))):
            with self.assertRaises(ValueError):
                call()
