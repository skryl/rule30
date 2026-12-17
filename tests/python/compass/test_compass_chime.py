from itertools import product
from unittest import TestCase

from research.compass.chime.compass_chime import (Line, compare, decode, encode, observe, offsets, phase,
                           ray, replay, span)
from research.compass.gray.compass_gray import Words, state
from research.compass.tally.compass_tally import Board, depth
from research.compass.turn.compass_turn import step, top
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class TestCompassChime(TestCase):
    def test_clock(self):
        total = 0
        for n in range(4096):
            self.assertEqual(phase(n), n+1+32*total)
            j = depth(n)
            self.assertEqual(phase(n) % (16 << j), (n+1) % (16 << j))
            self.assertEqual(phase(n+(1 << j))-phase(n), (33+16*j) << j)
            v = step(state(n))
            self.assertEqual(phase(v.index())-phase(n), span(j, v.index() > n+1))
            total += 1 << j

    def test_all_gate_inputs(self):
        for data in ("", "10"):
            q = Board(0, data)
            a, b = offsets(q, 0)
            self.assertGreater(a, b)
            values = set()
            for m in range(8):
                u = state(2*m)
                event = observe(Line(u, data))
                self.assertEqual(event.first, 0)
                self.assertEqual(event.latch, 1-u.bit(0))
                self.assertEqual(event.long, not (u.bit(0) or u.bit(1)))
                values.add((u.bit(0), u.bit(1), int(event.samples[0])))
            self.assertEqual(values, set(product(range(2), repeat=3)))

    def test_whole_patch(self):
        for n, data in ((0, ""), (1, "0"), (2, "10")):
            u = state(n)
            t = observe(Line(u, data)).next_tick
            old = encode(u, data)
            new = encode(step(u), data)
            self.assertEqual(decode(old, len(data)), (u, data))
            self.assertEqual(decode(new, len(data)), (step(u), data))
            _, (bits,) = sample(old, [(t, t+new.start-1, len(new.data)+2)])
            self.assertEqual(bits, "0"+new.data+"0")

    def test_cycles(self):
        for data in words(1):
            _, log = replay(Words(0, 0), 6, data)
            self.assertEqual([e.tick for e, _, _ in log],
                             [0, 4192, 29056, 30112, 32192, 33248])
            self.assertEqual([e.first for e, _, _ in log], [0, 2, 0, 1, 0, 4])
            self.assertEqual(log[-1][-1], Words(0, 6))

    def test_two_inputs(self):
        for j in range(6):
            n = top(j)
            b = n+(24 << j)
            seen = 0
            while True:
                self.assertEqual([i for i in range(j+6) if state(n).bit(i) != state(b).bit(i)],
                                 [j+2, j+4])
                if depth(n) == j+2:
                    self.assertEqual((state(n).bit(j+2), state(b).bit(j+2)), (0, 1))
                    self.assertEqual((state(n).bit(j+3), state(b).bit(j+3)), (0, 0))
                    break
                n, b = step(state(n)).index(), step(state(b)).index()
                seen += 1
            self.assertGreaterEqual(2*(seen-1), j)

    def test_change_choice(self):
        _, result = compare(3)
        self.assertEqual((result.edit, result.intermediate), ((2080, 2051), 5))
        self.assertEqual(result.common_tick, 70400)
        self.assertEqual(result.ordinary.next_tick, 367392)
        self.assertEqual(result.changed.next_tick, 103200)
        self.assertEqual(result.twin.next_tick, 103200)
        self.assertEqual(result.ordinary.first, result.changed.first)
        self.assertNotEqual(result.ordinary.latch, result.changed.latch)

    def test_change_address(self):
        _, result = compare(2, "0", near=True)
        self.assertEqual((result.edit, result.intermediate), ((3712, 3688), 3))
        self.assertEqual((result.ordinary.first, result.changed.first), (6, 3))
        self.assertEqual(result.common_tick, 8320)
        self.assertEqual((result.ordinary.next_tick, result.changed.next_tick), (667808, 16544))

    def test_suffix_growth(self):
        line = Line(Words(0, 0))
        first = line.bit(7, ray(line.q, 1))
        line.bit(8, -255)
        self.assertEqual(first, line.bit(7, ray(line.q, 1)))
        self.assertEqual(line.verify("python"), "python")

    def test_invalid(self):
        with self.assertRaises(ValueError):
            compare(-1)
        with self.assertRaises(ValueError):
            phase(-1)
        with self.assertRaises(ValueError):
            replay(Words(0, 0), 0)
