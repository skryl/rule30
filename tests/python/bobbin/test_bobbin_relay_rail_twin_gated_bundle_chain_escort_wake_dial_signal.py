"""Check label doubling, synchronized halting, and stray lows."""

from itertools import product
from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_dial_signal import (
    dimensions, encode, expected, padded, tag,
)


def step(table, state):
    pc, x, y = state
    if table[pc] == "halt":
        return state
    op, *targets = table[pc]
    if op == "incX":
        return targets[0], x+1, y
    if op == "incY":
        return targets[0], x, y+1
    if op == "decX":
        return targets[x == 0], max(x-1, 0), y
    if op == "decY":
        return targets[y == 0], x, max(y-1, 0)
    raise ValueError(op)


class TestEscortWakeDialSignal(TestCase):
    def test_labels(self):
        table = (("incX", 1), ("decX", 2, 4), ("incY", 3), ("decY", 0, 4), "halt")
        lifted = padded(table)

        def up(state):
            pc, x, y = state
            return tag(table, pc), x, y

        for state in product(range(5), range(3), range(3)):
            self.assertEqual(step(lifted, up(state)), up(step(table, state)))
            for factor in (13, 91, 637):
                self.assertEqual(encode(table, state, factor)%2, table[state[0]] == "halt")

    def test_clock(self):
        d = 8628
        g = 64*d*d+2
        span, ticks, _ = dimensions(g, d)
        self.assertEqual(span, 7445042847775170144)
        self.assertEqual(3*ticks%8, 4)
        rng = Random(5)
        for _ in range(40):
            i = 2*rng.getrandbits(250)
            k = span*i
            self.assertGreaterEqual(k, d*i)
            self.assertEqual((13+15*(132*k+534-d*i))%8, 7)
            t = 15*d*i+2*ticks*i
            self.assertTrue(expected(t))
            for _ in range(8):
                t += 3*ticks*(2*rng.getrandbits(250))
                self.assertTrue(expected(t))
            t += 3*ticks*(2*rng.getrandbits(250)+1)
            self.assertFalse(expected(t))

    def test_unsynchronized(self):
        self.assertFalse(expected(4))
        self.assertFalse(expected(4+8*10**100))
        self.assertTrue(expected(0))

    def test_invalid(self):
        for factor in (1, 12, 14):
            with self.assertRaises(ValueError):
                encode(("halt",), (0, 1, 0), factor)


if __name__ == "__main__":
    main()
