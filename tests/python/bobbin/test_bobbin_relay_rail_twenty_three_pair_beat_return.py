from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat import visits
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat_return import (
    Action, direct, observe, setup, trace,
)


class TestBeatReturn(TestCase):
    def test_selected_visit(self):
        for i in (0, 1, 4):
            n = 16+152*i
            for j, b, c, twin in product(range(i+1), range(2), range(2), range(2)):
                row = direct(i, j, f"{b}{c}", twin=twin)
                self.assertEqual(len(row.data), n+(290 if twin else 178))
                self.assertEqual(row.data[::-1][n+20:n+24], f"0{b}1{c}")
                a = int(j < i)
                f = c ^ (b & a)
                expected = [str(a), str(f), str(f)]
                self.assertEqual(observe(row, n, j, twin=twin)[1], expected)
                changed = observe(row, n, j, twin=twin, flip=True)[1]
                self.assertEqual(changed, [str(a), str(f), str(1-f)])
                waiting = visits(row, n, i)[1]
                self.assertEqual("".join(e.active for e in waiting), "1"*i+"0")
                for r, e in enumerate(waiting):
                    self.assertEqual(e.outputs[-1], str(c ^ (b & int(r < i))))

    def check_chain(self, actions, h, flip=None):
        row = setup(actions, h)
        delays = [a.m for a in actions]
        self.assertEqual(len(row.data), 16+sum(a.rays for a in actions))
        self.assertEqual((row.left, row.right), ("0", "0"))
        events = trace(row, delays, flip=flip)[1]
        self.assertEqual(len(events), len(actions))
        for j, (a, e) in enumerate(zip(actions, events, strict=True)):
            u, v, b, c = map(int, a.uvbc)
            g = int(h+u+v >= 2)
            result = c ^ (b & (1-g))
            self.assertEqual((e.incoming, e.carry, e.active, e.result),
                             tuple(map(str, (h, g, 1-g, result))))
            h = result ^ int(j == flip)
            self.assertEqual(e.outgoing, str(h))
        return events

    def test_every_input(self):
        for pins in map("".join, product("01", repeat=4)):
            stages = [Action(1, pins)]
            a = int(setup(stages, 0).data, 2)
            b = int(setup(stages, 1).data, 2)
            self.assertEqual(a ^ b, 1 << 9)
            for h in (0, 1):
                self.check_chain(stages, h)
        self.check_chain([], 0)

    def test_carried(self):
        stages = [Action(2, "0110"), Action(1, "0111"), Action(3, "1010")]
        first = self.check_chain(stages, 0)
        self.assertEqual(first[-1].outgoing, "0")
        for j in range(len(stages)):
            changed = self.check_chain(stages, 0, j)
            self.assertEqual(changed[:j], first[:j])
            self.assertEqual(changed[-1].outgoing, "1")
        self.assertEqual(trace(setup(stages, 0), [2, 1, 3], backend="python")[1], first)
        rng = Random(171)
        other = [Action(rng.randrange(1, 5), f"{rng.randrange(16):04b}") for _ in range(6)]
        self.check_chain(other, 1)
        self.check_chain(other, 1, 2)

    def test_invalid(self):
        for m, bits in ((-1, "0000"), (0, "0000"), (1, "110")):
            with self.assertRaises(ValueError):
                Action(m, bits)
        with self.assertRaises(ValueError):
            direct(1, 2, "01")
        with self.assertRaises(ValueError):
            setup([], 2)
        with self.assertRaises(ValueError):
            trace(setup([], 0), [], flip=0)
