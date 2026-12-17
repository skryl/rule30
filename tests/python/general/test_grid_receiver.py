"""Finite checks, literal cones and carry-word diagnostics for GridDelayGrowing."""

from itertools import product
import os
from pathlib import Path
import unittest

from research.forward_loom.weave.forward_loom_weave import history, step
from research.general.grid_delay import grid_receiver as r


BINARY = Path(__file__).resolve().parents[3] / "orbit_fast"


def words(n):
    return map("".join, product("01", repeat=n))


class ReceiverTest(unittest.TestCase):
    def test_geometry(self):
        for x, u in product(words(3), repeat=2):
            for v in ("", "0", "1", "11"):
                script = r.program(x, u, v, 2)
                t, pointer, s = list(history(script, 0))[-1]
                self.assertEqual(pointer, 1293)
                self.assertEqual((t, s), r.prediction(x, u, v, 2))

    def test_adders_and_interventions(self):
        for b, a in product(range(2), repeat=2):
            raw = 36 + 3 * a
            self.assertEqual(r.idle(raw, 6, 68), raw)
            y = r.idle(raw, 6, 19 + 34 * b) | r.TIP[0] << 6
            self.assertEqual(y >> 2 & 1, b)
            for c in range(2):
                z = r.evolve(y ^ (b ^ c) << 2, 7)
                self.assertEqual(z & 7, (a & c) + 2 * (a ^ c) + 4 * (1 - c))
            for v in range(2):
                raw = 289 + 2 * (1 - a) + 4 * v
                self.assertEqual(r.idle(raw, 9, 68), raw)
                y = r.idle(raw, 9, 19 + 34 * b) | r.TIP[0] << 9
                self.assertEqual(y >> 5 & 1, b)
                z = r.evolve(y, 10)
                self.assertEqual(2 * (z & 1) + (z >> 1 & 1), a + b + v)
                self.assertEqual((r.evolve(y ^ (1 << 5), 10) ^ z) & 2, 2)
                self.assertEqual((r.evolve(y ^ (1 << 9), 10) ^ z) & 3, 1 if v or b else 2)

    def test_increment_control(self):
        for a, h, s in product(range(4), range(4), range(2)):
            t = 19 + 26 * s + 34 * h
            y = step(r.contact(a, 10, t, s))
            self.assertEqual(r.low(y, 10), (a + h + s) % 4)
            self.assertEqual(r.coordinate(step(y), 10, -3), 1 - s)
            for q, b in product(range(4), range(2)):
                z = (y & ~(3 << 5)) | ((2 * (q % 2) + q // 2) << 5)
                z = (step(z) & ~(1 << 7)) | ((1 - b) << 7)
                self.assertEqual(r.low(r.evolve(z, 7), 10), (q + b) % 4)

    def test_register_taps(self):
        for a in range(4):
            taps = r.taps(a, 8)
            self.assertEqual(taps[:3], (-7, -8, -10))
            self.assertTrue(all(i > j for i, j in zip(taps, taps[1:])))
            self.assertEqual(r.idle(r.literal(a, 6), 6, 136), r.literal(a, 6))
        self.assertEqual(r.taps(1, 8), (-7, -8, -10, -12, -15, -18, -21, -22))

    def test_generated_output_space(self):
        for a, s in product(range(4), range(2)):
            width, n = 16, 4
            sites = r.taps(a, n)
            seen = set()
            gates = set()
            for h in range(1 << (n + 2)):
                y = r.contact(a, width, 19 + 26 * s + 34 * h, s)
                before, after = step(y), r.evolve(y, 9)
                q = r.low(before, width)
                self.assertEqual(r.low(after, width), (q + s) % 4)
                seen.add((r.low(after, width), tuple(r.coordinate(after, width, j)
                                                      for j in sites)))
                if a == 1:
                    self.assertEqual(r.coordinate(before, width, -6), int(q != 3))
                    self.assertEqual(r.octet(after, width), (r.octet(before, width) + s) % 8)
                    if q == 0:
                        b = r.coordinate(after, width, -7)
                        c = r.coordinate(after, width, -8)
                        self.assertEqual(r.coordinate(step(after), width, -8), b ^ c)
                        gates.add((b, c))
            self.assertEqual(len(seen), 1 << (n + 2))
            if a == 1:
                self.assertEqual(len(gates), 4)

    def test_carry_intervals(self):
        # A tiny finite seed makes the generic return proof affordable to replay.
        # The full receiver has a vastly longer certified return clock.
        x, p = 0b101 << 64, 16
        rays = [(r.evolve(x, p << i) ^ x).bit_length() - 1 for i in range(7)]
        self.assertEqual(rays, [57, 55, 49, 48, 40, 39, 37])
        for i in range(3):
            interval, n = p << i, 4
            phases = [r.evolve(x, interval * m) for m in range((1 << n) + 1)]
            target, source = rays[i + n], rays[i]
            codes = {}
            mask = ((1 << (source - target)) - 1) << (target + 1)
            for u, v in zip(phases, phases[1:]):
                bits = tuple(u >> j & 1 for j in rays[i:i + n])
                codes[bits] = (u ^ v) >> target & 1
                for west in (0, (1 << (target + 1)) - 1):
                    y = (x >> (source + 1) << (source + 1)) | (u & mask) | west
                    self.assertEqual((r.evolve(y, interval) ^ y) >> target & 1, codes[bits])
                    self.assertEqual((r.evolve(y, interval << n) ^ y) >> target, 1)
            self.assertEqual(len(codes), 1 << n)
            self.assertEqual(sum(codes.values()) % 2, 1)

    @unittest.skipUnless(BINARY.exists(), "build orbit_fast for literal checks")
    def test_raw_adders(self):
        for x, a in product(("0", "1"), range(2)):
            for v in (None, 0, 1):
                _, b, out = r.adder_replay(x, "0", a, v, binary=BINARY)
                self.assertEqual(b, 1 - int(x))
                self.assertEqual(out, a + b + (v or 0))

    @unittest.skipUnless(BINARY.exists(), "build orbit_fast for literal checks")
    def test_raw_carry(self):
        t, sample = r.replay("1", "0", "1", 1, binary=BINARY)
        self.assertEqual(t, 193233)
        self.assertEqual((r.octet(sample[1], 10), r.octet(sample[9], 10)), (3, 4))
        self.assertEqual(r.coordinate(sample[10], 10, -8), 1)
        t, sample = r.replay("1", "1", "", binary=BINARY)
        self.assertEqual(t, 38269)
        self.assertEqual((r.octet(sample[1], 10), r.octet(sample[9], 10)), (1, 1))

    @unittest.skipUnless(BINARY.exists() and os.getenv("GRID_DELAY_LONG"),
                         "set GRID_DELAY_LONG=1 for 16 ordinary writer cones")
    def test_raw_all_operands(self):
        for s in range(2):
            seen = set()
            for x in words(3):
                _, sample = r.replay(x, "101", str(s), binary=BINARY)
                first = r.octet(sample[1], 10)
                self.assertEqual(r.octet(sample[9], 10), (first + s) % 8)
                seen.add(first)
            self.assertEqual(seen, set(range(8)))


if __name__ == "__main__":
    unittest.main()
