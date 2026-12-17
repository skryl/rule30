"""Check the literal tape, local phase marks and recurring controlled writes."""

from itertools import product
import unittest

from research.forward_loom.weave.forward_loom_weave import step
from research.general.grid_delay import grid_receiver as r, grid_running as g
from research.general.grid_delay import grid_tape as tape


class ClockTest(unittest.TestCase):
    def test_every_phase_and_event(self):
        width = 48
        seed = g.five(width)
        alter = tape.install("111011000101", width)
        codes = {}
        for t in range(8192):
            m, phase = divmod(t, 512)
            signature = tape.clock(seed, width)
            self.assertEqual(signature, tape.clock(alter, width))
            self.assertEqual(codes.setdefault(phase, signature), signature)
            self.assertEqual(tape.positive(seed, width, tape.HIGH), phase == 35)
            self.assertEqual(tape.positive(seed, width, tape.CARRY), phase == 236)
            expected = (m >> 3) ^ (m & 1) ^ int(m % 8 == 7)
            self.assertEqual(tape.positive(seed, width, tape.HIGH + (-29,)),
                             phase == 35 and m >= 8)
            self.assertEqual(tape.positive(seed, width, tape.CARRY + (-29,)),
                             phase == 236 and bool(expected))
            seed, alter = step(seed), step(alter)
        self.assertEqual(len(set(codes.values())), 512)
        self.assertEqual([codes[t] for t in (0, 2, 3, 35, 236, 348)],
                         ["111000000", "100010000", "011100000",
                          "011101111", "110101000", "110111100"])


class TapeTest(unittest.TestCase):
    def test_all_raw_head_inputs(self):
        width = 52
        for raw in product(range(2), repeat=4):
            for suffix in ("", "101101011000011"):
                x = tape.install("".join(map(str, raw)) + suffix, width)
                self.assertEqual(tape.read(x, width), raw)
                y = r.evolve(x, 512)
                z = r.evolve(y, 512)
                p, q, a, b = raw
                self.assertEqual(tape.read(y, width), tape.first(*raw))
                self.assertEqual(tape.read(z, width), (p, q, a, b ^ (p | q)))
                self.assertEqual(tape.read(z, width), tape.second(*tape.read(y, width)))
                self.assertEqual(r.coordinate(z ^ step(z), width, -34), (b ^ (p | q)) | a)
                self.assertEqual(tape.read(r.evolve(x, 8192), width), tape.cycle(*raw))
                self.assertEqual(r.evolve(x, 32768) >> (width - 33), x >> (width - 33))

    def test_selector_and_output_edits(self):
        width = 40
        for raw in range(16):
            x = tape.install(f"{raw:04b}", width)
            y = r.evolve(x, 512)
            z = r.evolve(y, 512)
            for c in (0, 1):
                control = (y & ~(1 << (width - 30))) | c << (width - 30)
                expected = tape.second(c, *tape.read(y, width)[1:])
                self.assertEqual(tape.read(r.evolve(control, 512), width), expected)
                output = (z & ~(1 << (width - 33))) | c << (width - 33)
                self.assertEqual(r.coordinate(output ^ step(output), width, -34),
                                 c | r.coordinate(x, width, -32))

    def test_recurrent_uses(self):
        width = 48
        for raw in range(16):
            records = list(tape.rounds(f"{raw:04b}01001", width, 32769))
            self.assertEqual([t for t, _ in records], list(range(0, 32769, 8192)))
            bits = [tape.read(row, width) for _, row in records]
            self.assertEqual(bits[0], bits[4])
            self.assertEqual(len({(p, z) for p, _, z, _ in bits}), 4)
            self.assertEqual(bits[1:], [tape.cycle(*old) for old in bits[:4]])
            if bits[0][1] == 0:
                live = set()
                for (_, x), (_, _, z, _) in zip(records[:4], bits[:4]):
                    y = r.evolve(x, 1024)
                    if not z:
                        live.add((r.coordinate(y, width, -33),
                                  r.coordinate(y ^ step(y), width, -34)))
                self.assertEqual(live, {(0, 0), (1, 1)})

    def test_literal_tape_survives(self):
        width = 44
        rows = [tape.install(f"{i:08b}", width) for i in range(256)]
        for t in range(1026):
            if t in (0, 1, 511, 512, 1024, 1025):
                self.assertEqual(len({x >> (width - 37) for x in rows}), 256)
            rows = [step(x) for x in rows]
        for n in range(5):
            x = tape.install("11011010", width)
            shift = width - (33 + n)
            self.assertEqual(r.evolve(x, 32768 << n) >> shift, x >> shift)

    def test_generated_extension(self):
        width = 64
        x = tape.install("1010", width)
        taps = tuple((r.evolve(x, 32768 << k) ^ x).bit_length() - 1 - width for k in range(6))
        self.assertEqual(taps, (-35, -36, -38, -40, -42, -44))
        y = x
        extension = set()
        for _ in range(64):
            self.assertEqual(y >> (width - 33), x >> (width - 33))
            extension.add(g.physical(y, width, taps))
            self.assertEqual(tape.read(r.evolve(y, 1024), width), (1, 0, 1, 1))
            y = r.evolve(y, 32768)
        self.assertEqual(len(extension), 64)


if __name__ == "__main__":
    unittest.main()
