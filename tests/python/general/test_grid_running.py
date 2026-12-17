"""Literal Rule 30 checks for the Five controller and the single-pulse receiver."""

from itertools import product
from pathlib import Path
import unittest

from research.forward_loom.weave.forward_loom_weave import step
from research.general.grid_delay import grid_receiver as r, grid_running as g


BINARY = Path(__file__).resolve().parents[3] / "orbit_fast"


def put(x, i, value):
    return (x & ~(1 << i)) | (value << i)


class FiveTest(unittest.TestCase):
    def test_marker_and_all_states(self):
        sites = g.addresses(12)
        self.assertEqual(sites, (-3, -4, -12, -13, -16, -20, -22, -23, -25, -29, -30, -32))
        width = -sites[-1]
        stop = 8 << len(sites)
        frames = list(g.epochs(width, 2 * stop))
        self.assertEqual([t for t, _ in frames], list(range(0, 2 * stop, 8)))
        states = [g.physical(x, width, sites) for _, x in frames]
        self.assertEqual(len(set(states)), 1 << len(sites))
        self.assertEqual(states[:stop // 8], states[stop // 8:])
        for (_, x), (_, y) in zip(frames, frames[1:]):
            self.assertEqual(g.physical(y, width), g.advance(g.physical(x, width)))
        for t, x in frames:
            for j, site in enumerate(sites):
                # The entire strip above this ray has returned exactly at its level.
                self.assertEqual((x ^ g.five(width)) >> (width + site + 1) == 0,
                                 t % (8 << j) == 0)
                if t % (16 << j) == (8 << j):
                    self.assertEqual(g.active(x, width), site)

    def test_repeated_gate(self):
        width = 48
        gates = set()
        for _, row in g.epochs(width, 8 << 12):
            i = g.active(row, width)
            if i is None:
                continue
            # The observed blank gap alone certifies the burst length.
            n = (-i - 2) // 4
            for d in (0, 1):
                y = put(row, width + i, d)
                p, q, z = g.physical(y, width, (i - 1, i - 2, i - 3))
                for _ in range(n):
                    self.assertEqual(g.physical(y, width, (i, i - 1, i - 2, i - 3)),
                                     (d, p, q, z))
                    if d:
                        gates.add((d, p, q, z))
                    y = step(y)
                    self.assertEqual(g.physical(y, width, (i - 1, i - 2)),
                                     (p ^ d, q ^ (p | d)))
                    z ^= d & int(p == q)
                    y = step(y)
                    self.assertEqual(g.physical(y, width, (i - 1, i - 2, i - 3)), (p, q, z))
            # The other cases are generated without changing the source. Within
            # the blank gap, a low just to the east also meets the gate condition.
            for j in range(i + 1, -9):
                gates.add(g.physical(row, width, (j, j - 1, j - 2, j - 3)))
        self.assertEqual(len(gates), 16)

    def test_level_schedule(self):
        width = 40
        x = g.five(width)
        sites = g.addresses(10)
        for j, (i, target) in enumerate(zip(sites, sites[1:])):
            delay = 8 << j
            a = x
            sign = r.coordinate(r.evolve(a, delay), width, target)
            for _ in range(16):
                b = r.evolve(a, delay)
                d = r.coordinate(a, width, i)
                self.assertEqual(r.coordinate(b, width, i), 1 - d)
                self.assertEqual(r.coordinate(a ^ b, width, target), d ^ sign)
                self.assertEqual((b ^ x) >> (width + target + 1) == 0, bool(d))
                a = b

    def test_updates_and_selectors(self):
        width = 24
        for _, x in g.epochs(width, 128):
            a, b, d, _ = g.physical(x, width)
            mid = r.evolve(x, 4)
            y = r.evolve(mid, 4)
            u = d ^ (a & (1 - b))
            self.assertEqual(r.coordinate(step(x), width, -7), a & (1 - b))
            self.assertEqual(g.physical(mid, width, (-12, -11, -10)), (u, 0, a))
            for c, v in product(range(2), repeat=2):
                z = put(put(mid, width - 10, c), width - 12, v)
                self.assertEqual(r.coordinate(step(z) ^ z, width, -13), v)
                self.assertEqual(r.coordinate(r.evolve(z, 4), width, -12), v ^ (1 - c))
            a1, b1, _, e1 = g.physical(y, width)
            for v in range(2):
                z = put(y, width - 12, v)
                self.assertEqual(r.coordinate(r.evolve(z, 8), width, -13),
                                 e1 ^ (1 - (v & (a1 | b1))))

    def test_arbitrary_lower_tape(self):
        width = 40
        mask = (1 << (width - 13)) - 1
        for _, x in g.epochs(width, 128):
            for tape in (0, mask, 0x52A11):
                z = (x & ~mask) | tape
                for t in range(8):
                    self.assertEqual(g.marked(z, width), t == 0)
                    z = step(z)
                self.assertEqual(z >> (width - 13), r.evolve(x, 8) >> (width - 13))

    def test_reusable_interval(self):
        width = 40
        x = g.five(width)
        for n, target in enumerate(g.addresses(7)[1:], start=1):
            mask = (1 << (width + target + 1)) - 1
            for _, y in g.epochs(width, 8 << n):
                for suffix in (0, mask):
                    z = (y & ~mask) | suffix
                    self.assertEqual((r.evolve(z, 8 << n) ^ z) >> (width + target), 1)
            self.assertEqual((r.evolve(x, 8 << n) ^ x) >> (width + target), 1)


class RunningTest(unittest.TestCase):
    def test_generated_commands(self):
        for s in range(2):
            states = set()
            for m in range(32):
                t = (11 if s else 19) + 34 * m
                x = r.contact(1, 10, t, s)
                a = (m + 4) % 8
                self.assertEqual(4 * r.coordinate(x, 10, -7) + r.low(x, 10), a)
                z = [r.evolve(x, i) for i in range(10)]
                before = a if a % 4 == 1 else a ^ 4
                self.assertEqual(r.octet(z[1], 10), before)
                self.assertEqual(r.octet(z[9], 10), (before + s) % 8)
                self.assertEqual(r.coordinate(z[2], 10, -3), 1 - s)
                self.assertEqual(r.coordinate(z[3], 10, -3), s)
                low = 3 - a % 4 if s else (a + 1) % 4
                high, extra, spare = g.physical(z[3], 10, (-7, -8, -10))
                states.add((low, high, extra, spare))
                self.assertEqual(r.low(z[3], 10), low)
                self.assertEqual(high, int(a < 4))
                self.assertEqual(r.low(z[4], 10), 3 - low if s else -low % 4)
                self.assertEqual(r.coordinate(z[5], 10, -8), extra ^ (high & (low != 0)))
                if a == 7:
                    self.assertEqual(g.physical(z[6], 10, (-8, -9, -10)),
                                     (extra ^ s, extra & s, spare ^ (extra | s)))
                    self.assertEqual(g.physical(z[7], 10, (-9, -10)), (extra | s, spare))
            self.assertEqual(len(states), 32)

    def test_two_independent_diagnostics(self):
        for m, s, first, second in product(range(8), range(2), range(2), range(2)):
            x = r.contact(1, 10, (11 if s else 19) + 34 * m, s)
            y = step(put(r.evolve(x, 2), 7, 1 - first))
            z = step(put(y, 7, second))
            low = 3 - m % 4 if first else (m + 1) % 4
            self.assertEqual(r.low(y, 10), low)
            self.assertEqual(g.physical(y, 10, (-6, -3, -2)), (int(low != 0), first, 0))
            self.assertEqual(r.low(z, 10), 3 - low if second else -low % 4)
            self.assertEqual(r.coordinate(step(z) ^ y, 10, -8),
                             r.coordinate(y, 10, -7) & int(low != 0))

    @unittest.skipUnless(BINARY.exists(), "build orbit_fast for literal checks")
    def test_first_contact(self):
        for v in ("", "1"):
            t, _ = r.prediction("1", "1", v)
            self.assertEqual(g.first_contact("1", "1", v, ticks=t + 20, binary=BINARY), t)


if __name__ == "__main__":
    unittest.main()
